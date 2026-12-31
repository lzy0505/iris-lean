#!/usr/bin/env python3
"""Context packs for benchmark tasks: the project definitions and lemma signatures an LLM most
likely needs to prove one theorem, so that it does not have to grep / read the repository.

  ctxpack.py build TREE                    (re)build TREE/.ctxindex.pkl (about 3s; needs the Lean exe
                                           iptool/.lake/build/bin/ipctx: `cd iptool && lake build ipctx`)
  ctxpack.py TREE TASK_ID [budget]         print the pack of one task (default budget 6000 chars)
  ctxpack.py eval TREE [--ids FILE] [--budget N[,N..]] [--missed K] [--ilean ORIG_ROOT]
  ctxpack.py cheatsheet TREE [--ids FILE] [--top K] [--budget N] [--ilean ORIG_ROOT]

  pack(task, tree, budget_chars=6000, exclude=()) -> str
  pack_for_state(task, tree, state_text, budget_chars=2000, exclude=()) -> str   (ranked for a proof state)

A pack has up to three sections:
  # defs           source of definitions / structures / classes (binders kept, bodies cut at def_max)
  # lemmas         `name explicit-binders : statement` (implicit and instance binders dropped), the
                   name being the shortest one that resolves at the target
  # more (names)   further candidates by name only (cheap; `./ip -s NAME` shows the signature)
Candidates are the declarations usable at the target (imported modules, earlier in the same file).
They are ranked by a linear model over index-only features (see FEATS): reference by the statement or
by the unfolding of its definitions, vocabulary overlap, names, file proximity, imports, uses in the
remaining proofs of the tree, ...; then greedily packed by score - ln(length).

The index comes from the compiled environment of the tree (ctxindex.py), i.e. from the sorried
sources.  Only the metric (`used_decls`, `used_decls_ilean`, `evaluate`, `cheatsheet`) reads the `ref`
field of a task; the weights in P0 were tuned on that metric with the dev tasks only.
"""
import json, math, os, re, sys
from collections import Counter, defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ctxindex  # noqa: E402

# ----------------------------------------------------------------------------- per-tree state

IDENT = re.compile(r"(?<![\w.'!?₀-₉])(?:_root_\.)?[^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)*")


class Tree:
    def __init__(self, tree):
        I = ctxindex.load(tree)
        self.tree = os.path.abspath(tree)
        self.I = I
        self.D = D = I["decls"]
        self.mods, self.files = I["mods"], I["files"]
        self.modidx = {m: i for i, m in enumerate(self.mods)}
        self.fileidx = {f: i for i, f in enumerate(self.files)}
        self.visible = [set(v) for v in I["visible"]]
        self.byname = defaultdict(list)
        self.namespaces = set()
        self.bymod = defaultdict(list)
        for i, d in enumerate(D):
            self.byname[d["n"]].append(i)
            self.bymod[d["m"]].append(i)
            parts = d["n"].split(".")
            for j in range(1, len(parts)):
                self.namespaces.add(".".join(parts[:j]))
        self.tactics = set(I["tactics"])
        self._scopes = {}
        self._src = {}

    def src(self, m):
        if m not in self._src:
            self._src[m] = open(f"{self.tree}/{self.files[m]}", encoding="utf-8").read().split("\n")
        return self._src[m]

    # ---- scopes -------------------------------------------------------------------------
    _ns = re.compile(r"^\s*(namespace|end)\b\s*([^\s]*)")
    _sec = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|private|noncomputable|meta|mutual)\s+)*section\b\s*([^\s]*)")
    _open = re.compile(r"^\s*open\s+(?!scoped\b)(.*)$")
    _var = re.compile(r"^\s*variable\b(.*)$")

    def scope_events(self, m):
        """[(line, curns, opens(tuple), vars(frozenset))] snapshots after each scope-changing line."""
        if m in self._scopes:
            return self._scopes[m]
        L = self.src(m)
        stack = [dict(ns="", opens=[], vars=set())]
        ev = [(0, "", (), frozenset())]
        incomment = False
        for i, l in enumerate(L):
            if incomment:
                if "-/" in l:
                    incomment = False
                continue
            ls = l.lstrip()
            if ls.startswith("/-") and "-/" not in l:
                incomment = True
                continue
            top = stack[-1]
            mm = self._ns.match(l)
            changed = False
            if mm and not l.startswith(" "):
                if mm.group(1) == "namespace":
                    ns = (top["ns"] + "." + mm.group(2)).strip(".")
                    stack.append(dict(ns=ns, opens=list(top["opens"]), vars=set(top["vars"])))
                elif len(stack) > 1:
                    stack.pop()
                changed = True
            elif self._sec.match(l) and not l.startswith(" "):
                stack.append(dict(ns=top["ns"], opens=list(top["opens"]), vars=set(top["vars"])))
                changed = True
            else:
                mm = self._open.match(l)
                if mm and not l.startswith(" "):
                    body = mm.group(1)
                    body = re.sub(r"\(.*?\)|\bhiding\b.*|\brenaming\b.*", " ", body)
                    one = body.rstrip().endswith(" in") or body.strip() == "in"
                    names = [x for x in body.split() if x != "in"]
                    if one:
                        ev.append((i + 1, top["ns"], tuple(top["opens"] + self._resolve_ns(top["ns"], names)),
                                   frozenset(top["vars"]), i + 3))
                        continue
                    top["opens"] += self._resolve_ns(top["ns"], names)
                    changed = True
                else:
                    mm = self._var.match(l)
                    if mm:
                        j, txt = i, l
                        while j + 1 < len(L) and L[j + 1].startswith("  ") and j - i < 6:
                            j += 1; txt += " " + L[j]
                        top["vars"] |= binder_names(txt)
                        changed = True
            if changed:
                top = stack[-1]
                ev.append((i + 1, top["ns"], tuple(top["opens"]), frozenset(top["vars"])))
        self._scopes[m] = ev
        return ev

    def _resolve_ns(self, cur, names):
        out = []
        for x in names:
            parts = cur.split(".") if cur else []
            hit = False
            for j in range(len(parts), -1, -1):
                c = ".".join(parts[:j] + [x])
                if c in self.namespaces:
                    out.append(c); hit = True
            if not hit:
                out.append(x)
        return out

    def scope_at(self, m, line, declname=""):
        """-> Scope for a declaration starting at `line` of module index m."""
        best, best_in = (0, "", (), frozenset()), None
        for e in self.scope_events(m):
            if e[0] > line:
                break
            if len(e) == 5:  # `open X in`: only for a declaration starting right below
                if line <= e[4]:
                    best_in = e
                continue
            best, best_in = e, None
        opens = list(best_in[2]) if best_in is not None else list(best[2])
        return Scope(self, m, line, best[1], opens, best[3], declname)


def binder_names(txt):
    out = set()
    for mm in re.finditer(r"[\(\{\[⦃]\s*([^:()\[\]{}⦃⦄]*?)\s*:", txt):
        for x in mm.group(1).split():
            out.add(x)
    return out


class Scope:
    def __init__(self, T, m, line, ns, opens, vars_, declname=""):
        self.T, self.m, self.line, self.ns, self.vars = T, m, line, ns, vars_
        parts = ns.split(".") if ns else []
        dparts = declname.split(".")[:-1] if declname else []
        chain = []
        full = parts + dparts
        for j in range(len(full), -1, -1):
            chain.append(".".join(full[:j]))
        seen, pre = set(), []
        for c in chain + list(opens):
            if c not in seen:
                seen.add(c); pre.append(c)
        if "" not in seen:
            pre.append("")
        self.prefixes = pre
        self.vis = T.visible[m]

    def available(self, i):
        d = self.T.D[i]
        if d["m"] == self.m:
            return d["l"] < self.line
        return d["m"] in self.vis and not d.get("p")

    def lookup(self, tok):
        """Resolve an identifier (exactly) -> decl index or None."""
        T = self.T
        if tok.startswith("_root_."):
            cands = [tok[7:]]
        else:
            cands = [(p + "." + tok) if p else tok for p in self.prefixes]
        for c in cands:
            for i in T.byname.get(c, ()):
                if self.available(i):
                    return i
        return None

    def resolve(self, tok):
        """Resolve `a.b.c`, dropping trailing components (field access) if needed."""
        parts = tok.split(".")
        for j in range(len(parts), 0, -1):
            if parts[0] == "_root_" and j == 1:
                break
            r = self.lookup(".".join(parts[:j]))
            if r is not None:
                return r
        return None

    def short(self, i):
        """Shortest name that resolves to declaration i from this scope."""
        parts = self.T.D[i]["n"].split(".")
        for j in range(len(parts) - 1, -1, -1):
            s = ".".join(parts[j:])
            if self.lookup(s) == i:
                return s
        return self.T.D[i]["n"]


_trees = {}


def get_tree(tree):
    tree = os.path.abspath(tree)
    if tree not in _trees:
        _trees[tree] = Tree(tree)
    return _trees[tree]


def task_scope(T, task):
    m = T.fileidx[f'{task["pkg"]}/{task["file"]}']
    line = task["line"]
    me = task_decl(T, task)
    if me is not None:      # the range of a declaration starts at its doc comment / attributes
        line = min(line, T.D[me]["l"])
    sc = T.scope_at(m, line, task["name"] if task["name"] != "anon" else "")
    sc.line = line
    return sc


def task_decl(T, task):
    """Index entry of the task's own declaration (or None)."""
    m = T.fileidx[f'{task["pkg"]}/{task["file"]}']
    best = None
    last = task["name"].rsplit(".", 1)[-1]
    for i in T.bymod[m]:
        d = T.D[i]
        if d["l"] <= task["line"] + 3 and d["e"] >= task["line"] and d["n"].rsplit(".", 1)[-1] == last \
                and d["k"] not in ("field", "ctor"):
            if best is None or abs(d["l"] - task["line"]) < abs(T.D[best]["l"] - task["line"]):
                best = i
    if best is None:   # anonymous instance: by position
        for i in T.bymod[m]:
            d = T.D[i]
            if d["l"] <= task["line"] <= d["e"] and d["k"] not in ("field", "ctor", "meta"):
                return i
    return best


# ----------------------------------------------------------------------------- metric (uses ref)

CORE_TACTICS = set("""intro intros rintro exact apply refine simp simp_all rw rewrite unfold cases rcases obtain
have show constructor exists use left right rfl trivial omega decide induction case next all_goals any_goals
first try repeat skip done exfalso contradiction assumption subst specialize generalize calc conv congr ext
funext split by_cases match fun let at with using only from do then else if this suffices set rename_i
change dsimp simpa grind exact_mod_cast norm_num infer_instance symm delta injection revert clear as in
iprop hl hl_val hl_exp""".split())


def bound_names(proof):
    """Heuristic set of names bound inside a tactic proof."""
    out = set()
    for l in proof.split("\n"):
        for mm in re.finditer(r"%\s*([^\W\d][\w'₀-₉]*)", l):
            out.add(mm.group(1))
        for kw in ("with", " as "):
            k = l.find(kw)
            if k >= 0:
                out.update(IDENT.findall(l[k + len(kw):].split(":=")[0]))
        s = l.strip().lstrip("·").strip()
        w = s.split(" ", 1)[0] if s else ""
        if w in ("iintro", "intro", "intros", "rintro", "rename_i", "next", "case", "iloeb", "irename",
                 "iinduction", "induction", "ext", "funext", "refine"):
            if w != "refine":
                out.update(x for x in IDENT.findall(s.split("=>")[0]) if "." not in x)
        if w in ("have", "ihave", "obtain", "let", "set", "suffices", "replace", "ispecialize", "specialize"):
            head = re.split(r":=|:|\$\$", s[len(w):], maxsplit=1)[0]
            out.update(x for x in IDENT.findall(head) if "." not in x)
        for mm in re.finditer(r"(?:\bfun\b|λ|∀|∃|∑|Σ)\s*([^,=]*?)(?:=>|,|↦)", l):
            out.update(x for x in IDENT.findall(mm.group(1)) if "." not in x)
    return out


def used_decls(T, task, scope=None):
    """Project declarations referenced by the reference proof(s) of a task -> set of decl indices."""
    scope = scope or task_scope(T, task)
    me = task_decl(T, task)
    m = scope.m
    L = T.src(m)
    stmt = "\n".join(L[task["line"] - 1:task["hole_lines"][-1] if task.get("hole_lines") else task["line"] + 8])
    bound = set(scope.vars) | binder_names(stmt)
    U = set()
    for proof in task["ref"]:
        proof = ctxindex.strip_comments(proof)
        proof = re.sub(r'"[^"\n]*"', '""', proof)
        b = bound | bound_names(proof)
        for l in proof.split("\n"):
            s = l.strip()
            s = re.sub(r"^(?:[·.]\s*|<;>\s*|\(\s*)+", "", s)
            if s.startswith("by") and (len(s) == 2 or s[2] in " \n"):
                s = s[2:].strip()
            first = True
            for mm in IDENT.finditer(s):
                tok = mm.group(0)
                isfirst, first = (first and mm.start() == 0), False
                if isfirst and (tok in CORE_TACTICS or tok in T.tactics):
                    continue
                if mm.start() > 0 and s[mm.start() - 1] in ".":
                    continue  # `.foo` / `(e).foo` field access
                if mm.start() > 0 and s[mm.start() - 1] in "%":
                    continue
                head = tok.split(".")[0]
                if head in b and not tok.startswith("_root_."):
                    continue
                if tok in CORE_TACTICS and "." not in tok:
                    continue
                r = scope.resolve(tok)
                if r is not None and r != me and T.D[r]["k"] != "meta":
                    U.add(r)
    return U


_ilean = {}


def used_decls_ilean(T, task, root, me=None):
    """Exact variant of `used_decls`: the project constants the elaborator resolved inside the reference
    proof, read from the `.ilean` files of a built checkout `root` of the ORIGINAL sources (same layout
    as a tree).  Includes dot-notation uses (`h.trans`, `(foo ..).mp`) that the textual version skips.
    -> set of decl indices, or None if the proof / ilean cannot be located."""
    p = f"{root}/{task['pkg']}/.lake/build/lib/lean/{task['file'][:-5]}.ilean"
    if p not in _ilean:
        try:
            _ilean[p] = (json.load(open(p))["references"],
                         open(f"{root}/{task['pkg']}/{task['file']}", encoding="utf-8").read())
        except OSError:
            _ilean[p] = None
    if _ilean[p] is None:
        return None
    refs, src = _ilean[p]
    rngs = []
    for r in task["ref"]:
        k = src.find(r)
        if k < 0:
            return None
        l0 = src.count("\n", 0, k)
        rngs.append((l0, k - (src.rfind("\n", 0, k) + 1), l0 + r.count("\n")))
    if me is None:
        me = task_decl(T, task)
    V = set()
    for i in range(0, len(refs) - 1, 2):
        key, val = refs[i], refs[i + 1]
        if not isinstance(key, list) or key[0] != 0:
            continue
        name = key[2]
        if name.startswith("_private.") and ".0." in name:
            name = name.split(".0.", 1)[1]
        js = T.byname.get(name)
        if not js:
            continue
        for u in val.get("usages", ()):
            if any((u[0] > l0 or (u[0] == l0 and u[1] >= c0)) and u[0] <= l1 for l0, c0, l1 in rngs):
                V.update(j for j in js if T.D[j]["k"] != "meta" and j != me)
                break
    return V


# ----------------------------------------------------------------------------- ranking

# Features of a candidate declaration L for a target theorem (all computed from the index):
FEATS = (
    "m1", "m2", "m3",        # L is referenced by the statement / by a definition it refers to / one level deeper
    "m1d", "m2d", "m3d",     # ... and L is a def / abbrev (something to unfold)
    "o1", "o2", "o3",        # L's type mentions such constants (idf weighted, length normalised)
    "cov",                   # share of L's specific vocabulary that occurs in the statement closure
    "a1", "a2", "a3",        # L is named after such a constant (`inv_alloc` for `inv`)
    "cls",                   # L's type mentions a class that has an instance for a type of the statement
    "same", "near", "near5", # same file (earlier); proximity with scale 25 / 5 declarations
    "m1same", "o1same",      # interactions
    "name", "lcs",           # name-token overlap / longest common substring with the theorem name
    "knn", "fpop", "lpop",   # used by proofs of similar statements / of this file / anywhere (log)
    "d1", "d2", "aff",       # import distance 1 / 2; share of this file's references into L's module
    "k_inst", "k_field", "k_data", "k_class", "k_def", "k_pm", "generic",
    "ubi",                   # ubiquitous constant of the statement (listed by name only)
)
FI = {n: i for i, n in enumerate(FEATS)}
NF = len(FEATS)

P0 = dict(
    df_max=400,          # constants mentioned by more declaration types than this are "ubiquitous"
    norm=0.5, tau=25.0,
    depth=2, decay=0.5,  # unfolding depth of the statement's definitions (levels > 3 are discounted)
    alpha=1.3,           # cost awareness: rank by score - alpha * ln(chars)
    sig_max=220,         # truncation of a lemma line
    def_max=320,         # truncation of a definition
    tail=0.2,            # share of the budget for the names-only tail
    def_share=0.5,       # at most this share of the budget goes to definitions
    strip_impl=True,     # drop {implicit} and [instance] binders from lemma signatures
    # weights of the linear ranking model: logistic regression on (candidate, used?) pairs, then coordinate
    # ascent on the pack recall, fitted on the 100 DEV tasks only (dev_ids.txt), so that the other 763 tasks
    # are held out from the ranker as well as from the prompt/engine design.
    w=dict(
        m1=2.704, m2=1.461, m3=1.238, m1d=1.865, m2d=2.584, m3d=0.433, o1=0.251, o2=1.567, o3=0.882,
        cov=2.562, a1=0.821, a2=0.734, a3=-0.992, cls=0.323, same=-0.061, near=1.105, near5=0.88,
        m1same=-0.494, o1same=0.137, name=1.098, lcs=1.999, knn=-0.094, fpop=0.588, lpop=0.396, d1=0.772,
        d2=0.325, aff=1.23, k_inst=-2.536, k_field=-1.107, k_data=-2.095, k_class=0.693, k_def=0.549,
        k_pm=-0.334, generic=-0.554, ubi=1.515),
)

DEFKINDS = ("def", "abbrev", "class", "struct", "ind", "opaque")
KWOF = dict(abbrev="abbrev", struct="structure", ind="inductive", opaque="opaque", inst="instance")
_tok = re.compile(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+|\d+|[^\W\d_]+")


def name_tokens(n):
    last = n.rsplit(".", 2)[-2:] if "." in n else [n]
    out = set()
    for part in last:
        for t in _tok.findall(part):
            t = t.lower()
            if len(t) > 1:
                out.add(t)
    return out


def is_deflike(d):
    k = d["k"]
    return k in DEFKINDS and not d.get("th") or (k == "inst" and not d.get("th") and bool(d.get("b")))


def _prep(T):
    """Tree-wide statistics for ranking (computed once per process, ~0.15s)."""
    if hasattr(T, "idf"):
        return
    D = T.D
    n = len(D)
    df = [0] * n
    users = [[] for _ in range(n)]
    for i, d in enumerate(D):
        for c in d["t"]:
            df[c] += 1
            users[c].append(i)
    T.df, T.users = df, users
    top = math.log((n + 1) / 2)
    T.idf = [math.log((n + 1) / (1 + x)) / top for x in df]
    pop = [0] * n
    fpop = defaultdict(Counter)   # module -> Counter(decl)
    T.proof_uses = {}
    for i, d in enumerate(D):
        if not d["v"]:
            continue
        ts = set(d["t"])
        vs = [c for c in d["v"] if c not in ts]
        if d.get("th"):
            T.proof_uses[i] = vs
        for c in vs:
            pop[c] += 1
            fpop[d["m"]][c] += 1
    T.pop, T.fpop = pop, fpop
    T.lpop = [math.log1p(x) for x in pop]
    T.ntok = [name_tokens(d["n"]) for d in D]
    tdf = Counter()
    for s in T.ntok:
        tdf.update(s)
    T.tokidf = {t: math.log((n + 1) / (1 + c)) for t, c in tdf.items()}
    T.pm = [1 if T.mods[d["m"]].startswith(("Iris.ProofMode", "IrisTest", "IrisITreeTest", "Iris.Std.Linter",
                                             "Iris.Examples", "Iris.Std.RocqPorting")) else 0 for d in D]
    T.children, T.parent = defaultdict(list), {}
    for i, d in enumerate(D):
        if d["k"] in ("field", "ctor"):
            for j in T.byname.get(d["n"].rsplit(".", 1)[0], ()):
                if D[j]["m"] == d["m"] and D[j]["k"] in ("class", "struct", "ind"):
                    T.children[j].append(i)
                    T.parent[i] = j
    T.deflike = [is_deflike(d) for d in D]
    T.low = [d["n"].rsplit(".", 1)[-1].lower() for d in D]
    T.seg = defaultdict(list)
    for i, lw in enumerate(T.low):
        for sgm in set(lw.replace("'", "").split("_")):
            T.seg[sgm].append(i)
    # anonymous instances (never referred to by name)
    T.anon = [d["k"] == "inst" and (d["s"].startswith(":") or not d["s"]
              or d["n"].rsplit(".", 1)[-1] not in d["s"].split(":")[0]) for d in D]
    # classes implemented for each type-like constant: const -> {class: 1}
    T.classes_of = defaultdict(set)
    iscls = [d["k"] == "class" for d in D]
    for i, d in enumerate(D):
        if d["k"] == "inst":
            cl = [c for c in d["t"] if iscls[c]]
            if cl:
                for c in d["t"]:
                    if not iscls[c] and D[c]["k"] in ("struct", "ind", "def", "abbrev", "opaque"):
                        T.classes_of[c].update(cl)
    # static per-declaration part of the feature vector
    T.static = []
    for i, d in enumerate(D):
        k, th = d["k"], d.get("th")
        x = [0.0] * NF
        if th:
            x[FI["lpop"]] = T.lpop[i]
        if k == "inst":
            x[FI["k_inst"]] = 1.0
        elif k in ("field", "ctor"):
            x[FI["k_field" if th else "k_data"]] = 1.0
        elif k in ("class", "struct", "ind"):
            x[FI["k_class"]] = 1.0
        elif k in ("def", "abbrev", "opaque"):
            x[FI["k_def"]] = 1.0
        T.static.append(x)


def statement_consts(T, task, scope, me):
    """Project constants of the statement: from the environment, else textually."""
    D = T.D
    if me is not None:
        return set(D[me]["t"]), me
    m = scope.m
    L = T.src(m)
    end = task["hole_lines"][0] if task.get("hole_lines") else task["line"] + 6
    stmt = ctxindex.strip_comments("\n".join(L[task["line"] - 1:end]))
    return text_consts(T, scope, stmt, set(scope.vars) | binder_names(stmt)), None


def text_consts(T, scope, text, bound=()):
    """Project constants named in a piece of Lean text (identifiers resolved from the scope; constants
    hidden behind notation are not found)."""
    S = set()
    for tok in IDENT.findall(text):
        if tok.split(".")[0] in bound:
            continue
        r = scope.resolve(tok)
        if r is not None and T.D[r]["k"] != "meta":
            S.add(r)
    return S


def _lcs(a, b):
    """Length of the longest common substring."""
    best = 0
    prev = [0] * (len(b) + 1)
    for ca in a:
        cur = [0] * (len(b) + 1)
        for j, cb in enumerate(b):
            if ca == cb:
                v = cur[j + 1] = prev[j] + 1
                if v > best:
                    best = v
        prev = cur
    return best


def features(T, task, P=P0, consts=None):
    """-> (scope, me, {decl: feature vector in FEATS order}).  `consts` replaces the constants of the
    theorem statement (used by `pack_for_state`)."""
    _prep(T)
    D, idf, df = T.D, T.idf, T.df
    scope = task_scope(T, task)
    me = task_decl(T, task)
    S, me = statement_consts(T, task, scope, me)
    if consts is not None:
        S = set(consts)
    m, line = scope.m, scope.line
    S.discard(me)
    dfmax = P["df_max"]
    avail = scope.available
    F = {}
    static = T.static
    (iM1, iO1, iCOV, iA1, iCLS, iSAME, iNEAR, iNEAR5, iM1S, iO1S, iNAME, iLCS, iKNN, iFPOP, iD1, iD2, iAFF, iPM,
     iGEN) = (FI[x] for x in ("m1", "o1", "cov", "a1", "cls", "same", "near", "near5", "m1same", "o1same", "name",
                              "lcs", "knn", "fpop", "d1", "d2", "aff", "k_pm", "generic"))

    def feat(i):
        f = F.get(i)
        if f is None:
            f = F[i] = static[i][:]
        return f

    # definitional closure of the statement: level -> {const: weight}
    lev = [dict((c, idf[c]) for c in S if df[c] <= dfmax)]
    seen = set(S)
    cur = lev[0]
    for hop in range(P["depth"]):
        nxt = {}
        for p, w in cur.items():
            d = D[p]
            if not (d["k"] in DEFKINDS or d["k"] == "inst"):
                continue
            pw = idf[p] if hop < 2 else w * P["decay"]
            for c in set(d["v"]) | set(d["t"]):
                if c in seen or c == me or df[c] > dfmax:
                    continue
                x = idf[c] * pw
                if x > nxt.get(c, 0.0):
                    nxt[c] = x
        seen.update(nxt)
        if hop < 2:
            lev.append(nxt)
        else:           # deeper unfoldings share the third bucket
            for c, x in nxt.items():
                lev[2][c] = x
        cur = nxt
    iUBI = FI["ubi"]
    for c in S:
        if df[c] > dfmax and avail(c) and not T.anon[c]:
            feat(c)[iUBI] = 1.0
    for li, L in enumerate(lev):
        for c, w in L.items():
            if avail(c):
                f = feat(c)
                f[iM1 + li] = w
                if D[c]["k"] in ("def", "abbrev"):
                    f[iM1 + 3 + li] = w
            for i in T.users[c]:
                if i != me and avail(i):
                    feat(i)[iO1 + li] += w
            for i in T.about(c):       # lemmas named after c (`iOwn_update` is about `iOwn`)
                if i != me and avail(i):
                    f = feat(i)
                    if w > f[iA1 + li]:
                        f[iA1 + li] = w
    # classes with an instance for a type of the statement
    cls = set()
    for c in S:
        cls |= T.classes_of.get(c, set())
    for k in cls:
        if df[k] <= 1500:
            w = idf[k]
            for i in T.users[k]:
                if i != me and D[i].get("th") and D[i]["k"] != "inst" and avail(i):
                    f = feat(i)
                    if w > f[iCLS]:
                        f[iCLS] = w
    # same file
    mine = [i for i in T.bymod[m] if D[i]["l"] < line and i != me]
    k = len(mine)
    tau = P["tau"]
    for r, i in enumerate(mine):
        f = feat(i)
        f[iSAME] = 1.0
        f[iNEAR] = 1.0 / (1.0 + (k - 1 - r) / tau)
        f[iNEAR5] = 1.0 / (1.0 + (k - 1 - r) / 5.0)
    # usage by proofs of similar statements / of the same file
    Sw = sum(lev[0].values()) or 1.0
    sim = Counter()
    for c, w in lev[0].items():
        for p in T.users[c]:
            if p in T.proof_uses:
                sim[p] += w
    for p, s in sim.items():
        s = s / (Sw + T.tot(p, dfmax) - s + 1e-9)   # weighted Jaccard
        for c in T.proof_uses[p]:
            if c != me and D[c].get("th") and avail(c):
                feat(c)[iKNN] += s
    for c, n in T.fpop[m].items():
        if c != me and D[c].get("th") and avail(c):
            feat(c)[iFPOP] = math.log1p(n)
    # normalisation, name overlap, import distance, module affinity
    myname = task["name"].rsplit(".", 1)[-1].lower() if task["name"] != "anon" else ""
    myt = name_tokens(task["name"]) if myname else set()
    tnorm = sum(T.tokidf.get(t, 8.0) for t in sorted(myt)) or 1.0
    dep = T.depths(m)
    aff = T.affinity(m)
    norm = P["norm"]
    for i, f in F.items():
        o1, o2 = f[iO1], f[iO1 + 1]
        if o1 or o2 or f[iO1 + 2]:
            tot = T.tot(i, dfmax)
            nrm = (1.0 + tot) ** norm
            f[iCOV] = (o1 + o2) / (tot + 1e-9)
            f[iO1] = o1 / nrm
            f[iO1 + 1] = o2 / nrm
            f[iO1 + 2] /= nrm
        if f[iSAME]:
            f[iM1S] = f[iM1]
            f[iO1S] = f[iO1]
        sh = myt & T.ntok[i]
        if sh:
            f[iNAME] = sum(T.tokidf.get(t, 8.0) for t in sorted(sh)) / tnorm
            lw = T.low[i]
            f[iLCS] = _lcs(myname, lw) / max(len(myname), len(lw))
        mi = D[i]["m"]
        x = dep.get(mi, 9)
        if x == 1:
            f[iD1] = 1.0
        elif x == 2:
            f[iD2] = 1.0
        f[iAFF] = aff.get(mi, 0.0)
        if T.pm[i] and not f[iSAME]:
            f[iPM] = 1.0
        if D[i].get("th") and T.tot(i, dfmax) < 0.5:
            f[iGEN] = 1.0
    return scope, me, F


def _tot(T, i, dfmax):
    c = T.__dict__.setdefault("_totc", {})
    k = (i, dfmax)
    if k not in c:
        c[k] = sum(T.idf[x] for x in T.D[i]["t"] if T.df[x] <= dfmax)
    return c[k]


def _depths(T, m):
    """Import distance of every module reachable from module m."""
    c = T.__dict__.setdefault("_depc", {})
    if m not in c:
        d, q = {m: 0}, [m]
        imps = T.I["imports"]
        while q:
            x = q.pop(0)
            for y in imps[x]:
                if y not in d:
                    d[y] = d[x] + 1
                    q.append(y)
        c[m] = d
    return c[m]


def _affinity(T, m):
    """Share of the references made by the declarations of module m that go to each other module."""
    c = T.__dict__.setdefault("_affc", {})
    if m not in c:
        cnt = Counter()
        D = T.D
        for i in T.bymod[m]:
            for x in set(D[i]["t"]) | set(D[i]["v"]):
                if D[x]["m"] != m and T.df[x] <= 400:
                    cnt[D[x]["m"]] += 1
        tot = sum(cnt.values()) or 1
        c[m] = {k: v / tot for k, v in cnt.items()}
    return c[m]


def _about(T, c):
    """Declarations whose name contains the name of constant c as a `_`-delimited part."""
    cache = T.__dict__.setdefault("_aboutc", {})
    r = cache.get(c)
    if r is None:
        stem = T.low[c]
        r = []
        if len(stem) >= 3:
            segs = stem.split("_")
            first = max(segs, key=len)
            pat = re.compile(r"(?:^|_)" + re.escape(stem) + r"(?:$|_|')")
            for i in T.seg.get(first, ()):
                if i != c and T.D[i].get("th") and pat.search(T.low[i]):
                    r.append(i)
        cache[c] = r
    return r


Tree.tot, Tree.depths, Tree.affinity, Tree.about = _tot, _depths, _affinity, _about


def score(T, F, P=P0):
    """-> {decl: score} (linear in the features)."""
    W = [P["w"].get(n, 0.0) for n in FEATS]
    nz = [(j, w) for j, w in enumerate(W) if w]
    D, anon = T.D, T.anon
    out = {}
    for i, f in F.items():
        if anon[i] or D[i]["k"] == "meta":
            continue
        s = 0.0
        for j, w in nz:
            x = f[j]
            if x:
                s += w * x
        out[i] = s
    return out


# ----------------------------------------------------------------------------- rendering

def strip_binders(sig, kinds="{[⦃"):
    """Drop top-level implicit / instance binder groups in front of the top-level colon."""
    out, i, n = [], 0, len(sig)
    depth = 0
    while i < n:
        c = sig[i]
        if depth == 0 and c == ":" and sig[i:i + 2] != ":=":
            out.append(sig[i:])
            break
        if c in ctxindex.OPEN:
            if depth == 0 and c in kinds:
                # skip the whole group
                j, dd = i, 0
                while j < n:
                    if sig[j] in ctxindex.OPEN:
                        dd += 1
                    elif sig[j] in ctxindex.CLOSE:
                        dd -= 1
                        if dd == 0:
                            break
                    j += 1
                i = j + 1
                while i < n and sig[i] == " ":
                    i += 1
                continue
            depth += 1
        elif c in ctxindex.CLOSE:
            depth = max(0, depth - 1)
        out.append(c)
        i += 1
    return "".join(out)


def binders_only(sig):
    """The part of a signature in front of its top-level colon."""
    depth = 0
    for i, c in enumerate(sig):
        if c in ctxindex.OPEN:
            depth += 1
        elif c in ctxindex.CLOSE:
            depth = max(0, depth - 1)
        elif c == ":" and depth == 0:
            return sig[:i].strip()
    return sig.strip()


_namehead = re.compile(r"(?:\(priority[^)]*\)\s*)?([^\s:({\[⦃]+)?\s*")


def render(T, scope, i, P=P0):
    """-> (text, is_definition) one line for declaration i."""
    d = T.D[i]
    k = d["k"]
    name = scope.short(i)
    s = d["s"]
    mm = _namehead.match(s)   # the signature source starts with the declared name
    rest = s[mm.end():]
    if T.deflike[i]:
        rest = strip_binders(rest, "[")
        body = ctxindex.collapse(d.get("b", ""))
        txt = ctxindex.collapse(f"{KWOF.get(k, k)} {name} {rest} {body}")
        if len(txt) > P["def_max"]:
            txt = txt[:P["def_max"]] + "…"
        return txt, True
    rest = strip_binders(rest, "{[⦃" if P["strip_impl"] else "[")
    txt = f"{name} {rest}".strip()
    if len(txt) > P["sig_max"]:
        txt = txt[:P["sig_max"]] + "…"
    if k == "field":
        j = T.parent.get(i)
        if j is not None and T.D[j]["k"] == "struct":   # `h.mp` style projections: say what `h` is
            ps = T.D[j]["s"]
            pm = _namehead.match(ps)
            txt += f"  (field of {pm.group(1) or ''} {binders_only(strip_binders(ps[pm.end():], '['))})"
    return txt, False


def nameonly_of(F):
    j = FI["ubi"]
    return {i for i, f in F.items() if f[j]}


def rank(T, scope, sc, P=P0, cost=None):
    """Candidates in pack order; with alpha > 0 long lines are demoted (score - alpha * ln(chars))."""
    order = sorted(sc, key=lambda i: -sc[i])
    alpha = P["alpha"]
    if not alpha:
        return order
    head, key = order[:400], {}
    for i in head:
        txt, _ = cost(i) if cost else render(T, scope, i, P)
        key[i] = sc[i] - alpha * math.log(len(txt) + 20)
    head.sort(key=lambda i: -key[i])
    return head + order[400:]


def select(T, scope, order, budget, P=P0, cost=None, nameonly=()):
    """Greedy selection in rank order.
    -> (defs, lems, names, shown): lists of (decl, text); shown = decls whose signature / definition is
    visible (including fields / constructors visible inside a shown structure)."""
    D = T.D
    main_budget = budget * (1 - P["tail"])
    def_budget = budget * P["def_share"]
    defs, lems, shown, used, dused = [], [], set(), 0, 0
    rest = []
    full = False
    for i in order:
        d = D[i]
        if i in shown:
            continue
        if full or i in nameonly:
            rest.append(i)
            if len(rest) > 600:
                break
            continue
        if not d.get("th") and d["k"] in ("field", "ctor"):
            j = T.parent.get(i)      # data field / constructor: show the parent declaration instead
            rest.append(i)
            if j is None or j in shown or not scope.available(j):
                continue
            i = j
        txt, isdef = cost(i) if cost else render(T, scope, i, P)
        c = len(txt) + 1
        if (not isdef and ":" not in txt) or used + c > main_budget - 14 or (isdef and dused + c > def_budget):
            rest.append(i)
            if main_budget - used < 100:
                full = True
            continue
        used += c
        shown.add(i)
        if isdef:
            dused += c
            defs.append((i, txt))
            for ch in T.children.get(i, ()):
                if re.search(r"(?<![\w.])" + re.escape(D[ch]["n"].rsplit(".", 1)[-1]) + r"(?![\w'])", txt):
                    shown.add(ch)
        else:
            lems.append((i, txt))
    room = budget - used - 30
    names = []
    seen = set()
    for i in rest:
        if i in shown or i in seen:
            continue
        seen.add(i)
        nm = scope.short(i)
        if room - len(nm) - 1 < 0:
            break
        room -= len(nm) + 1
        names.append((i, nm))
    return defs, lems, names, shown


def pack_for_state(task, tree, state_text, budget_chars=2000, exclude=()):
    """Like `pack`, but ranked for an arbitrary proof state (e.g. the goal in front of a failing tactic)
    instead of the theorem statement: the constants named in `state_text` (hypothesis names excluded)
    take the place of the statement constants.  Notation is not expanded, so only constants that are
    written by name in the state count; same-file proximity and name similarity still apply."""
    T = get_tree(tree)
    _prep(T)
    scope = task_scope(T, task)
    hyps = set()
    for l in state_text.split("\n"):       # `H1 H2 : P` / `x✝ : T` context lines
        mm = re.match(r"\s*([^:⊢]*?)\s*:(?!=)", l)
        if mm and not l.lstrip().startswith(("⊢", "case ")):
            hyps.update(x.strip("✝") for x in mm.group(1).split())
    S = text_consts(T, scope, state_text.replace("✝", ""), hyps)
    pre = features(T, task, P0, consts=S)
    return build_pack(T, task, budget_chars, P0, pre, exclude)[0]


def build_pack(T, task, budget=6000, P=P0, pre=None, exclude=()):
    """-> (text, shown: decls with signature/definition, named: decls listed by name only)."""
    scope, me, F = pre or features(T, task, P)
    sc = score(T, F, P)
    if exclude:
        ex = set(exclude)
        sc = {i: v for i, v in sc.items() if T.D[i]["n"] not in ex and scope.short(i) not in ex}
    order = rank(T, scope, sc, P)
    defs, lems, names, shown = select(T, scope, order, budget, P, nameonly=nameonly_of(F))
    out = []
    if defs:
        out.append("# defs")
        out += [txt for _, txt in defs]
    if lems:
        out.append("# lemmas")
        out += [txt for _, txt in lems]
    if names:
        out.append("# more (names)")
        out.append(" ".join(nm for _, nm in names))
    return "\n".join(out), shown, {i for i, _ in names} - shown


def pack(task, tree, budget_chars=6000, exclude=()):
    """Context pack (text) for one task of the benchmark tree.  `exclude`: declaration names (full or as
    printed) to leave out, e.g. those already covered by a static cheat sheet."""
    return build_pack(get_tree(tree), task, budget_chars, exclude=exclude)[0]


# ----------------------------------------------------------------------------- evaluation

def evaluate(tree, tasks, budgets=(3000, 6000, 10000), P=P0, ids=None, ilean=None):
    """Metric rows.  The answer key is extracted textually from `ref` (or, with `ilean` = root of a built
    checkout of the original sources, from the elaborator's reference data)."""
    T = get_tree(tree)
    rows = []
    for t in tasks:
        if ids is not None and t["id"] not in ids:
            continue
        pre = features(T, t, P)
        U = used_decls_ilean(T, t, ilean, pre[1]) if ilean else None
        if U is None:
            U = used_decls(T, t, pre[0])
        row = dict(id=t["id"], U=U)
        for b in budgets:
            text, shown, named = build_pack(T, t, b, P, pre)
            row[b] = (shown, named, len(text))
        rows.append(row)
    return rows


def summarize(rows, budgets):
    out = []
    n = len(rows)
    for b in budgets:
        rec = rsig = full = 0.0
        for r in rows:
            U = r["U"]
            shown, named, _ = r[b]
            inp = shown | named
            rec += len(U & inp) / len(U) if U else 1.0
            rsig += len(U & shown) / len(U) if U else 1.0
            full += U <= inp
        sizes = sorted(r[b][2] for r in rows)
        out.append(dict(budget=b, recall=rec / n, recall_sig=rsig / n, full=full / n, mean=sum(sizes) / n,
                        p90=sizes[int(n * 0.9)]))
    return out


def fmt_summary(label, rows, budgets):
    lines = []
    for s in summarize(rows, budgets):
        lines.append(f'{label:5} n={len(rows):4} budget={s["budget"]:6} recall={s["recall"]:.3f} '
                     f'(sig/def shown {s["recall_sig"]:.3f}) full_recall={s["full"]:.3f} '
                     f'chars mean={s["mean"]:.0f} p90={s["p90"]}')
    return "\n".join(lines)


class _FullScope:
    """Stand-in scope that prints fully qualified names."""
    def __init__(self, T):
        self.T = T

    def short(self, i):
        return self.T.D[i]["n"]


def cheatsheet(tree, tasks, ids=None, top=40, budget=6000, P=P0, ilean=None):
    """Candidates for a static cheat sheet: the declarations used most often by the reference proofs of
    the given tasks (READS `ref`), with how often the pack of that budget misses them."""
    T = get_tree(tree)
    rows = evaluate(tree, tasks, (budget,), P, ids, ilean)
    use, miss = Counter(), Counter()
    for r in rows:
        shown, named, _ = r[budget]
        for u in r["U"]:
            use[u] += 1
            if u not in shown and u not in named:
                miss[u] += 1
    fs = _FullScope(T)
    sheet = sorted(use, key=lambda u: (-miss[u], -use[u]))[:top]
    cover = set(sheet)
    rec0 = rec1 = 0.0
    for r in rows:
        U = r["U"]
        inp = r[budget][0] | r[budget][1]
        rec0 += len(U & inp) / len(U) if U else 1.0
        rec1 += len(U & (inp | cover)) / len(U) if U else 1.0
    out = [f"# static sheet of the {len(sheet)} most missed declarations: recall@{budget} "
           f"{rec0 / len(rows):.3f} -> {rec1 / len(rows):.3f} ({len(rows)} tasks)",
           "# used/missed  declaration"]
    for u in sheet:
        txt, _ = render(T, fs, u, dict(P, sig_max=200, def_max=200))
        out.append(f"{use[u]:3}/{miss[u]:<3} {txt}")
    return "\n".join(out)


def main(argv):
    if len(argv) >= 2 and argv[0] == "build":
        ctxindex.build(argv[1], verbose=True)
        return
    if len(argv) >= 2 and argv[0] in ("eval", "cheatsheet"):
        tree = os.path.abspath(argv[1])
        tasks = json.load(open(f"{tree}/tasks.json"))
        budgets, ids, missed, top, ilean = (3000, 6000, 10000), None, 0, 40, None
        a = argv[2:]
        while a:
            if a[0] == "--ids":
                ids = set(open(a[1]).read().split()); a = a[2:]
            elif a[0] == "--budget":
                budgets = tuple(int(x) for x in a[1].split(",")); a = a[2:]
            elif a[0] == "--missed":
                missed = int(a[1]); a = a[2:]
            elif a[0] == "--top":
                top = int(a[1]); a = a[2:]
            elif a[0] == "--ilean":
                ilean = os.path.abspath(a[1]); a = a[2:]
            else:
                raise SystemExit(f"unknown option {a[0]}")
        if argv[0] == "cheatsheet":
            print(cheatsheet(tree, tasks, ids, top, budgets[-1] if len(budgets) == 1 else 6000, ilean=ilean))
            return
        rows = evaluate(tree, tasks, budgets, ids=ids, ilean=ilean)
        print(fmt_summary("tasks", rows, budgets))
        T = get_tree(tree)
        kinds, tot = Counter(), 0
        for r in rows:
            for u in r["U"]:
                d = T.D[u]
                k = d["k"]
                kinds["lemma (theorem / Prop field / Prop instance)" if d.get("th") else
                      "def/abbrev (unfold)" if k in ("def", "abbrev", "opaque", "inst") else
                      "type / class / constructor / data field"] += 1
                tot += 1
        print(f"used declarations: {tot} ({tot / max(1, len(rows)):.1f} per task; "
              f"{sum(1 for r in rows if not r['U'])} tasks use none)")
        for k, v in kinds.most_common():
            print(f"  {v / tot:.2f} {k}")
        if missed:
            miss, use = Counter(), Counter()
            for r in rows:
                shown, named, _ = r[budgets[-1]]
                for u in r["U"]:
                    use[u] += 1
                    if u not in shown and u not in named:
                        miss[u] += 1
            print(f"most missed at budget {budgets[-1]} (missed/used kind name):")
            for u, c in miss.most_common(missed):
                print(f'{c:4}/{use[u]:<4} {T.D[u]["k"]:6} {T.D[u]["n"]}')
        return
    tree = os.path.abspath(argv[0])
    tasks = json.load(open(f"{tree}/tasks.json"))
    task = next((t for t in tasks if t["id"] == argv[1]), None)
    if task is None:
        raise SystemExit(f"no task with id {argv[1]}")
    print(pack(task, tree, int(argv[2]) if len(argv) > 2 else 6000))


if __name__ == "__main__":
    main(sys.argv[1:])
