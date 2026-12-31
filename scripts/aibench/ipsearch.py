#!/usr/bin/env python3
"""Declaration search over a benchmark tree.

  ipsearch.py build TREE              -> writes TREE/.ctxindex.pkl (Lean environment based, see ctxindex.py)
                                         and TREE/.ipindex.json (textual fallback)
  ipsearch.py TREE QUERY [QUERY..]    -> search without a task context
  search(task_meta, queries) -> str   (used by `ip -s`)

Each query is a string of space-separated terms that must all occur (case/underscore-insensitive) in
the name, the Rocq alias or the signature of a declaration; `a|b` = either.  With the environment
index, hits are restricted to declarations usable at the task (imported, or earlier in the file),
printed with the shortest name that resolves there, and ranked by: exact name > terms in the name >
terms in the signature, then by relevance to the task statement (the context-pack score).
"""
import json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# ----------------------------------------------------------------------------- textual fallback

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|nonrec|unsafe|partial|scoped|local|meta)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([^\s:({\[]+)?")
NS = re.compile(r"^(namespace|section|end)\b\s*([^\s]*)")


def index_file(path, rel):
    try:
        lines = open(path, encoding="utf-8").read().split("\n")
    except Exception:
        return []
    out, stack = [], []
    i, n = 0, len(lines)
    while i < n:
        l = lines[i]
        m = NS.match(l)
        if m:
            kw, name = m.group(1), m.group(2)
            if kw == "namespace":
                stack.append(("ns", name))
            elif kw == "section":
                stack.append(("sec", name))
            elif stack:
                stack.pop()
            i += 1
            continue
        m = DECL.match(l)
        if m and not l.startswith(" "):
            kind, name = m.group(1), m.group(2) or ""
            sig = []
            j = i
            while j < n and j < i + 14:
                t = lines[j]
                if j > i and (not t.strip() or (not t.startswith(" ") and not t.startswith(")"))):
                    break
                cut = None
                for stop in (":= by", ":=", " where", " by sorry"):
                    k = t.find(stop)
                    if k >= 0 and (cut is None or k < cut):
                        cut = k
                if cut is not None:
                    sig.append(t[:cut])
                    break
                sig.append(t)
                j += 1
            text = " ".join(s.strip() for s in sig)
            text = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", text)
            ns = ".".join(x for k, x in stack if k == "ns" and x)
            full = (ns + "." + name) if ns and name else name
            out.append(dict(n=full, k=kind, f=rel, l=i + 1, s=text))
        i += 1
    return out


def build_text(tree):
    idx = []
    for pkg in ("Iris", "IrisITree"):
        root = f"{tree}/{pkg}"
        for dp, dn, fn in os.walk(root):
            if ".lake" in dp:
                dn[:] = []
                continue
            for f in sorted(fn):
                if f.endswith(".lean"):
                    p = os.path.join(dp, f)
                    idx += index_file(p, os.path.relpath(p, tree))
    json.dump(idx, open(f"{tree}/.ipindex.json", "w"))
    return idx


def build(tree):
    """Build both indexes; returns the textual one (list of {n,k,f,l,s})."""
    tree = os.path.abspath(tree)
    try:
        import ctxindex
        ctxindex.build(tree)
    except Exception as e:  # ipctx not built / tree not compiled: the textual index still works
        print(f"ipsearch: environment index not built ({e}); using the textual index", file=sys.stderr)
    return build_text(tree)


_cache = {}


def load(tree):
    if tree not in _cache:
        p = f"{tree}/.ipindex.json"
        _cache[tree] = json.load(open(p)) if os.path.exists(p) else build_text(tree)
    return _cache[tree]


def _norm(x):
    return x.lower().replace("_", "")


def _alts(q):
    return [[_norm(a) for a in p.split("|") if a] for p in q.split()]


def search_text(T, pats, limit=12, width=240):
    idx = load(T["tree"])
    me = f'{T["pkg"]}/{T["file"]}'
    alts = [[_norm(a) for a in p.split("|") if a] for p in pats]
    hits = []
    for d in idx:
        if "h" not in d:
            d["h"] = _norm(d["n"]); d["hs"] = _norm(d["s"])
        if all(any(a in d["hs"] or a in d["h"] for a in al) for al in alts):
            if d["f"] == me and d["l"] >= T.get("line", 10**9):
                continue  # declared after (or is) the target
            inname = sum(any(a in d["h"] for a in al) for al in alts)
            score = (-inname, 0 if d["f"] == me else 1, len(d["s"]))
            hits.append((score, d))
    hits.sort(key=lambda x: x[0])
    out = []
    for _, d in hits[:limit]:
        s = d["s"]
        if len(s) > width:
            s = s[:width] + "…"
        out.append(f'{d["f"].split("/", 1)[1]}:{d["l"]}  {s}')
    if len(hits) > limit:
        out.append(f"(+{len(hits) - limit} more)")
    return "\n".join(out) if out else "no match"


# ----------------------------------------------------------------------------- environment index

_ctx = {}


def _context(T):
    """-> (Tree, scope or None, relevance scores {decl: float}) for a task meta dict."""
    import ctxpack
    key = (T["tree"], T.get("pkg"), T.get("file"), T.get("line"))
    if key in _ctx:
        return _ctx[key]
    tr = ctxpack.get_tree(T["tree"])
    ctxpack._prep(tr)
    if "hay" not in tr.__dict__:
        tr.hay = []
        for d in tr.D:
            nm = _norm(d["n"])
            al = _norm(" ".join(d.get("a", ())))
            tr.hay.append((nm, nm.rsplit(".", 1)[-1], al, _norm(d["s"] + " " + d.get("b", "")[:300])))
    scope, sc = None, {}
    f = f'{T.get("pkg")}/{T.get("file")}'
    if f in tr.fileidx and T.get("line"):
        try:
            scope, me, F = ctxpack.features(tr, T)
            sc = ctxpack.score(tr, F, ctxpack.P0)
        except Exception:
            scope = tr.scope_at(tr.fileidx[f], T["line"], T.get("name", ""))
    _ctx[key] = (tr, scope, sc)
    return _ctx[key]


def search_env(T, q, limit=12, width=240):
    import ctxpack
    tr, scope, sc = _context(T)
    alts = _alts(q)
    if not alts:
        return "empty query"
    D = tr.D
    hits, partial = [], []
    for i, d in enumerate(D):
        if d["k"] == "meta" or tr.anon[i]:
            continue
        nm, last, al, sg = tr.hay[i]
        nin = nsig = 0
        for a in alts:
            if any(x in nm or x in al for x in a):
                nin += 1
            elif any(x in sg for x in a):
                nsig += 1
        if nin + nsig == 0:
            continue
        if scope is not None and not scope.available(i):
            continue
        exact = len(alts) == 1 and any(x == last or x == nm for x in alts[0])
        key = (-(nin + nsig), not exact, -nin, -sc.get(i, -5.0), tr.pm[i], len(d["s"]))
        (hits if nin + nsig == len(alts) else partial).append((key, i))
    note = ""
    if not hits and partial and len(alts) > 1:
        best = min(k[0] for k, _ in partial)
        hits = [(k, i) for k, i in partial if k[0] == best]
        note = f"no declaration matches all {len(alts)} terms; best partial matches ({-best} terms):\n"
    if not hits:
        return "no match"
    hits.sort()

    class _S:   # no task context: print full names
        @staticmethod
        def short(i):
            return D[i]["n"]
    out = []
    P = dict(ctxpack.P0, sig_max=width, def_max=width)
    for _, i in hits[:limit]:
        txt, _ = ctxpack.render(tr, scope or _S, i, P)
        d = D[i]
        if not d.get("th") and d["k"] in ("field", "ctor"):
            txt = f'{txt}   ({d["k"]} of {d["n"].rsplit(".", 1)[0]})'
        elif d["k"] == "inst" and d.get("th"):
            txt = "instance " + txt
        out.append(txt)
    if len(hits) > limit:
        out.append(f"(+{len(hits) - limit} more; add terms to narrow)")
    return note + "\n".join(out)


def search_one(T, pats, limit=12, width=240):
    try:
        return search_env(T, " ".join(pats), limit, width)
    except Exception:
        return search_text(T, pats, limit, width)


def search(T, queries):
    """Each query is a string of space-separated terms (all must occur, case/underscore-insensitive,
    in the declaration name or signature; `a|b` = either)."""
    if not queries:
        return "usage: ./ip -s 'term1 term2' ['other query' ..]"
    out = []
    for q in queries:
        r = search_one(T, q.split())
        out.append(f"## {q}\n{r}" if len(queries) > 1 else r)
    return "\n".join(out)


if __name__ == "__main__":
    if sys.argv[1] == "build":
        print(len(build(os.path.abspath(sys.argv[2]))), "declarations indexed")
    else:
        print(search(dict(tree=os.path.abspath(sys.argv[1]), pkg="", file=""), sys.argv[2:]))
