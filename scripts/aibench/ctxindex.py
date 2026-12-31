#!/usr/bin/env python3
"""Environment-based declaration index of a benchmark tree (shared by ctxpack.py and ipsearch.py).

  build(tree)  runs the Lean exe `iptool/.lake/build/bin/ipctx` once over all built modules of the
               tree (about 2s) and writes TREE/.ctxindex.pkl
  load(tree)   -> Index

Per declaration: full name, kind, module, source range, signature / body source text, the project
constants mentioned by its type (`t`) and by its value (`v`, auxiliary `_proof_n`/`match_n`
constants folded into their owner).  Nothing here looks at the benchmark answer key.
"""
import json, os, pickle, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
IPCTX = os.environ.get("IPCTX", f"{HERE}/iptool/.lake/build/bin/ipctx")
PKGS = ("Iris", "IrisITree")
VERSION = 10


def lean_path(tree):
    ps = [f"{tree}/Iris/.lake/build/lib/lean", f"{tree}/Iris/.lake/packages/Qq/.lake/build/lib/lean",
          f"{tree}/Iris/.lake/packages/batteries/.lake/build/lib/lean",
          f"{tree}/IrisITree/.lake/build/lib/lean",
          f"{tree}/IrisITree/.lake/packages/Coinductive/.lake/build/lib/lean"]
    return ":".join(ps)


# ----------------------------------------------------------------------------- source slicing

OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"
KW = ("theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "opaque",
      "axiom", "example")
MODS = ("private", "protected", "public", "noncomputable", "nonrec", "unsafe", "partial", "scoped",
        "local", "meta", "@[expose]")
_ws = re.compile(r"\s+")


def strip_comments(s):
    """Remove `--` line comments and `/- -/` block comments (not doc-aware; good enough)."""
    out, i, n = [], 0, len(s)
    while i < n:
        c = s[i]
        if c == "-" and s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if c == "/" and s.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if s.startswith("/-", j):
                    depth += 1; j += 2
                elif s.startswith("-/", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            i = j
            continue
        if c == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            out.append(s[i:j + 1]); i = j + 1
            continue
        out.append(c); i += 1
    return "".join(out)


def split_head(text):
    """text of a declaration (may start with doc comment / attributes / modifiers).
    -> (attrs, kw, rest) where rest starts right after the keyword."""
    s = strip_comments(text).lstrip()
    attrs = []
    while True:
        if s.startswith("@["):
            depth, j = 0, 1
            while j < len(s):
                if s[j] == "[":
                    depth += 1
                elif s[j] == "]":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            attrs.append(s[2:j]); s = s[j + 1:].lstrip()
            continue
        m = re.match(r"(private|protected|public|noncomputable|nonrec|unsafe|partial|scoped|local|meta)\b\s*", s)
        if m:
            s = s[m.end():]
            continue
        break
    m = re.match(r"(class\s+inductive|class\s+abbrev|theorem|lemma|def|abbrev|instance|structure|class|inductive|"
                 r"opaque|axiom|example)\b", s)
    if not m:
        return attrs, "", s
    return attrs, _ws.sub(" ", m.group(1)), s[m.end():]


def split_sig(rest):
    """Split `name binders : type := body` at the first top-level `:=` / `where` / `\n  |`.
    -> (sig, body)  (body includes the separator)."""
    depth, i, n = 0, 0, len(rest)
    while i < n:
        c = rest[i]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0:
            if c == ":" and rest.startswith(":=", i):
                return rest[:i], rest[i:]
            if c == "w" and rest.startswith("where", i) and (i == 0 or rest[i - 1].isspace()) and \
                    (i + 5 >= n or rest[i + 5].isspace()):
                return rest[:i], rest[i:]
            if c == "\n":
                m = re.match(r"\n\s*\|(?![|=])", rest[i:])
                if m:
                    return rest[:i], rest[i:]
        i += 1
    return rest, ""


def collapse(s):
    return _ws.sub(" ", s).strip()


# ----------------------------------------------------------------------------- build

def tree_modules(tree):
    """{module: (pkg, relative source file)} for all built modules with a source file."""
    out = {}
    for pkg in PKGS:
        lib = f"{tree}/{pkg}/.lake/build/lib/lean"
        for dp, dn, fn in os.walk(lib):
            for f in fn:
                if f.endswith(".olean"):
                    rel = os.path.relpath(os.path.join(dp, f), lib)[:-6]
                    src = f"{tree}/{pkg}/{rel}.lean"
                    if os.path.exists(src):
                        out[rel.replace("/", ".")] = (pkg, f"{pkg}/{rel}.lean")
    return out


def stamp(tree, mods=None):
    """Newest mtime of the compiled modules / sources: the index is stale when this changes."""
    mods = mods or tree_modules(tree)
    t = 0.0
    for m, (pkg, src) in mods.items():
        for p in (f"{tree}/{src}", f"{tree}/{pkg}/.lake/build/lib/lean/{m.replace('.', '/')}.olean"):
            try:
                t = max(t, os.path.getmtime(p))
            except OSError:
                pass
    return t


def dump(tree, mods):
    with tempfile.NamedTemporaryFile(suffix=".jsonl", delete=False) as f:
        out = f.name
    roots = sorted({m.split(".")[0] for m in mods})
    env = dict(os.environ, LEAN_PATH=lean_path(tree))
    if not os.path.exists(IPCTX):
        raise RuntimeError(f"{IPCTX} not found: run `lake build ipctx` in {HERE}/iptool")
    try:
        r = subprocess.run([IPCTX, out, ",".join(roots)] + sorted(mods), cwd=f"{tree}/Iris", env=env,
                           capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError(f"ipctx failed: {r.stderr[-2000:]}")
        return [json.loads(l) for l in open(out, encoding="utf-8")]
    finally:
        os.unlink(out)


def build(tree, verbose=False):
    tree = os.path.abspath(tree)
    mods = tree_modules(tree)
    rows = dump(tree, mods)
    modrows = {r["mod"]: r for r in rows if "mod" in r}
    crows = [r for r in rows if "n" in r and not r["n"].startswith("Rocq.")]
    modlist = sorted(mods)
    modidx = {m: i for i, m in enumerate(modlist)}

    # ---- imports / visibility
    direct, public = {}, {}
    for m in modlist:
        imps = modrows.get(m, {}).get("imports", [])
        direct[m] = {i["m"] for i in imps if i["m"] in modidx}
        public[m] = {i["m"] for i in imps if i["m"] in modidx and i["pub"]}
    pubclo = {}

    def clo(m):
        if m in pubclo:
            return pubclo[m]
        pubclo[m] = s = {m}
        for x in public[m]:
            s |= clo(x)
        return s
    visible = []
    for m in modlist:
        s = set()
        for x in direct[m]:
            s |= clo(x)
        s.discard(m)
        visible.append(sorted(modidx[x] for x in s))

    # ---- declarations
    src = {}

    def lines_of(m):
        if m not in src:
            src[m] = open(f"{tree}/{mods[m][1]}", encoding="utf-8").read().split("\n")
        return src[m]

    keep, by_name = [], {}
    for r in crows:
        if "l" not in r or r.get("aux") or r["m"] not in modidx:
            continue
        name = r.get("u", r["n"])
        last = name.rsplit(".", 1)[-1]
        if last.startswith("_") or "._@." in name or "_hyg" in name or name.startswith("_aux") or "._aux_" in name:
            continue
        keep.append(r)
    # parent projections (`C.toD`) and structure constructors share the range of their structure:
    # drop them (references are redirected to the structure by `owner`)
    rng = {(r["m"], r["l"], r["e"]) for r in keep if r["k"] in ("class", "struct")}
    snames = {r["n"] for r in keep if r["k"] in ("class", "struct")}
    sends = {(r["m"], r["e"]): r for r in keep if r["k"] in ("class", "struct")}

    def is_parent_proj(r):
        st = sends.get((r["m"], r["e"]))
        return st is not None and st is not r and st["l"] <= r["l"] <= st.get("sl", st["l"])
    keep = [r for r in keep if not (r["k"] not in ("class", "struct") and (r["m"], r["l"], r["e"]) in rng)
            and not (r["k"] == "ctor" and r["n"].rsplit(".", 1)[0] in snames) and not is_parent_proj(r)]
    keep.sort(key=lambda r: (modidx[r["m"]], r["l"], r.get("sc", 0), r["n"]))
    for i, r in enumerate(keep):
        by_name[r["n"]] = i
    # owner of auxiliary constants: longest proper prefix that is a kept declaration
    def owner(n):
        while "." in n:
            n = n.rsplit(".", 1)[0]
            if n in by_name:
                return by_name[n]
        return None
    extra_v = {}
    for r in crows:
        if r["n"] in by_name:
            continue
        if r["k"] not in ("def", "thm", "opaque"):
            continue
        o = owner(r["n"])
        if o is not None:
            extra_v.setdefault(o, set()).update(r["v"])
            extra_v[o].update(x for x in r["t"])

    corenames, coreidx = [], {}
    decls = []
    for i, r in enumerate(keep):
        L = lines_of(r["m"])
        text = "\n".join(L[r["l"] - 1:r["e"]])
        if r["k"] in ("ctor",) or r.get("proj"):
            kw, attrs = ("ctor" if r["k"] == "ctor" else "field"), []
            # a field / constructor: its own lines inside the parent declaration
            t = strip_comments(text)
            t = re.sub(r"^\s*\|\s*", "", t)
            sig, body = t, ""
            name_in_src = True
        else:
            attrs, kw, rest = split_head(text)
            sig, body = split_sig(rest)
            if not kw:  # syntax / macro / elab / initialize / deriving / register_option ...
                kw = "meta"
        k = r["k"]
        if kw == "meta":
            kind = "meta"
        elif kw == "instance" or r.get("inst"):
            kind = "inst"
        elif kw in ("ctor", "field"):
            kind = kw
        elif k == "thm":
            kind = "thm"
        elif k in ("class", "struct", "ind"):
            kind = k
        elif kw == "abbrev" or r.get("red"):
            kind = "abbrev"
        elif k == "def":
            kind = "def"
        else:
            kind = k  # opaque / axiom
        tl, cl = [], []
        for c in r["t"]:
            j = by_name.get(c)
            if j is None:
                o = owner(c) if c.split(".")[0] in ("Iris", "IrisITree", "_private") else None
                if o is not None:
                    j = o
            if j is not None:
                if j != i:
                    tl.append(j)
            else:
                if c not in coreidx:
                    coreidx[c] = len(corenames); corenames.append(c)
                cl.append(coreidx[c])
        vs = set(r["v"]) | extra_v.get(i, set())
        vl = sorted({by_name[c] for c in vs if c in by_name and by_name[c] != i})
        alias = [a.split(None, 1)[1].strip() for a in attrs if a.startswith("rocq_alias") and " " in a]
        d = dict(n=r.get("u", r["n"]), k=kind, m=modidx[r["m"]], l=r["l"], e=r["e"],
                 s=collapse(sig)[:700], t=sorted(set(tl)), c=sorted(set(cl)), v=vl)
        if body:
            d["b"] = body.strip("\n")[:1500] if kind not in ("thm",) else ""
            if kind == "thm" or (kind == "inst" and k == "thm"):
                d["b"] = ""
        if r.get("priv"):
            d["p"] = 1
        if k == "thm" or r.get("prop"):
            d["th"] = 1
        if alias:
            d["a"] = alias
        if "fields" in r:
            d["fl"] = r["fields"]
        simp = [a for a in attrs if re.match(r"(simp|ext|reducible|irreducible|elab_as_elim|refl|symm|trans)\b", a)]
        if simp:
            d["at"] = simp
        decls.append(d)

    # tactic keywords declared in the tree (first atom of syntax / macro / elab rules)
    tac = set()
    for m in modlist:
        for l in lines_of(m):
            mm = re.match(r'\s*(?:scoped\s+|local\s+)?(?:syntax|macro|elab)\b[^"]*"([A-Za-z_][\w!?]*)\s*"', l)
            if mm:
                tac.add(mm.group(1))
    idx = dict(version=VERSION, tree=tree, stamp=stamp(tree, mods), mods=modlist, files=[mods[m][1] for m in modlist],
               visible=visible, imports=[sorted(modidx[x] for x in direct[m]) for m in modlist],
               decls=decls, core=corenames, tactics=sorted(tac))
    tmp = f"{tree}/.ctxindex.pkl.{os.getpid()}.tmp"
    with open(tmp, "wb") as f:
        pickle.dump(idx, f, protocol=pickle.HIGHEST_PROTOCOL)
    os.replace(tmp, f"{tree}/.ctxindex.pkl")   # atomic: concurrent readers never see a partial file
    if verbose:
        print(f"{len(decls)} declarations, {len(modlist)} modules -> {tree}/.ctxindex.pkl")
    return idx


_cache = {}


def load(tree):
    tree = os.path.abspath(tree)
    if tree not in _cache:
        p = f"{tree}/.ctxindex.pkl"
        idx = None
        if os.path.exists(p):
            with open(p, "rb") as f:
                idx = pickle.load(f)
            if idx.get("version") != VERSION:
                idx = None
            elif idx.get("stamp") != stamp(tree):     # tree changed since the index was built
                try:
                    idx = build(tree)
                except Exception as e:
                    print(f"ctxindex: stale index kept ({e})", file=sys.stderr)
        _cache[tree] = idx if idx is not None else build(tree)
    return _cache[tree]


if __name__ == "__main__":
    build(sys.argv[1], verbose=True)
