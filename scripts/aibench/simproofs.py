#!/usr/bin/env python3
"""Leave-one-out variant of the benchmark: the proofs of all OTHER theorems are visible.

  neighbours(task, tree, k=3, maxchars=1200) -> str   statements + proofs of the k most similar theorems
  make_ref_dir(task, tree, ws)                        ws/ref = library sources with every proof except the task's
  simproofs.py eval TREE [--ids FILE] [--k K]         no-AI check of the neighbour choice (reads `ref`)
  simproofs.py TREE TASK_ID                           print the neighbours of one task

The proofs come from the `ref` field of tasks.json (the text each hole had).  Similarity uses statements
and names only: idf-weighted Jaccard of statement tokens, overlap of name parts, same file / directory.
The weights are fixed a priori (not fitted)."""
import json, math, os, re, shutil, sys
from collections import Counter

TOK = re.compile(r"[^\W\d][\w'.!?₀-₉]*|[^\w\s()\[\]{},:;]+")
_S = {}


def _stmt(src, t):
    return src[t["decl_start"]:t["holes"][0][0]].decode(errors="replace")


def _full(src, t):
    out, pos = [], t["decl_start"]
    for (a, b), ref in zip(t["holes"], t["ref"]):
        out.append(src[pos:a].decode(errors="replace")); out.append(ref); pos = b
    return "".join(out)


def _name_parts(n):
    return set(p.lower() for p in re.split(r"[._']|(?<=[a-z])(?=[A-Z])", n or "") if p and not p.isdigit())


def state(tree):
    if tree in _S:
        return _S[tree]
    tasks = json.load(open(f"{tree}/tasks.json"))
    srcs = {}
    rows = []
    for t in tasks:
        f = f'{t["pkg"]}/{t["file"]}'
        if f not in srcs:
            srcs[f] = open(f"{tree}/{f}", "rb").read()
        st = re.sub(r"--.*", "", _stmt(srcs[f], t))
        rows.append(dict(t=t, f=f, toks=Counter(TOK.findall(st)), name=_name_parts(t["name"]), text=_full(srcs[f], t)))
    df = Counter()
    for r in rows:
        df.update(r["toks"].keys())
    n = len(rows)
    idf = {w: math.log((n + 1) / (1 + c)) for w, c in df.items()}
    for r in rows:
        r["w"] = {w: idf[w] for w in r["toks"]}
        r["tot"] = sum(r["w"].values())
    _S[tree] = dict(rows=rows, byid={r["t"]["id"]: r for r in rows}, srcs=srcs, tasks=tasks)
    return _S[tree]


def ranked(task, tree):
    S = state(tree)
    me = S["byid"][task["id"]]
    out = []
    for r in S["rows"]:
        if r is me:
            continue
        inter = sum(v for w, v in me["w"].items() if w in r["w"])
        jac = inter / (me["tot"] + r["tot"] - inter + 1e-9)
        nm = len(me["name"] & r["name"]) / (len(me["name"] | r["name"]) or 1)
        same = 0.15 if r["f"] == me["f"] else (0.05 if os.path.dirname(r["f"]) == os.path.dirname(me["f"]) else 0.0)
        out.append((jac + 0.5 * nm + same, r))
    out.sort(key=lambda x: -x[0])
    return out


def neighbours(task, tree, k=3, maxchars=1200):
    parts = []
    for _, r in ranked(task, tree)[:k]:
        txt = r["text"].strip("\n")
        if len(txt) > maxchars:
            txt = txt[:maxchars].rsplit("\n", 1)[0] + "\n  …"
        parts.append(txt)
    return "\n\n".join(parts)


def make_ref_dir(task, tree, ws):
    """ws/ref: the sources with the proofs of all other benchmark theorems put back (the task's stay `sorry`)."""
    S = state(tree)
    for pkg in ("Iris", "IrisITree"):
        shutil.copytree(f"{tree}/{pkg}", f"{ws}/ref/{pkg}", ignore=shutil.ignore_patterns(".lake"))
    byfile = {}
    for t in S["tasks"]:
        byfile.setdefault(f'{t["pkg"]}/{t["file"]}', []).append(t)
    for f, ts in byfile.items():
        src = S["srcs"][f]
        fills = sorted((a, b, t["ref"][i].encode()) for t in ts if t["id"] != task["id"]
                       for i, (a, b) in enumerate(t["holes"]))
        out, pos = [], 0
        for a, b, txt in fills:
            out.append(src[pos:a]); out.append(txt); pos = b
        out.append(src[pos:])
        open(f"{ws}/ref/{f}", "wb").write(b"".join(out))


def _heads(proof):
    return [l.strip().lstrip("·").strip().split(" ")[0] for l in proof.split("\n")[1:] if l.strip()]


def _lemmas(proof, names):
    return set(w for w in re.findall(r"[^\W\d][\w'.!?₀-₉]*", proof) if w in names or w.rsplit(".", 1)[-1] in names)


def evaluate(tree, ids=None, k=3):
    """How much of a task's reference proof the shown neighbours anticipate (no AI)."""
    import difflib, random
    S = state(tree)
    names = set((r["t"]["name"] or "").rsplit(".", 1)[-1] for r in S["rows"])
    # lemma-like identifiers: anything with an underscore that is not a bound name heuristic
    rnd = random.Random(0)
    acc = dict(sim=[], rnd=[])
    for r in S["rows"]:
        if ids and r["t"]["id"] not in ids:
            continue
        mine = "\n".join(r["t"]["ref"])
        mh = _heads(mine)
        ml = set(w for w in re.findall(r"[^\W\d][\w'.!?₀-₉]*", mine) if "_" in w)
        others = [x for x in S["rows"] if x is not r]
        for key, nb in (("sim", [x for _, x in ranked(r["t"], tree)[:k]]), ("rnd", rnd.sample(others, k))):
            txt = "\n".join("\n".join(x["t"]["ref"]) for x in nb)
            nl = set(w for w in re.findall(r"[^\W\d][\w'.!?₀-₉]*", txt) if "_" in w)
            best = max(difflib.SequenceMatcher(None, mh, _heads("\n".join(x["t"]["ref"]))).ratio() for x in nb)
            acc[key].append((len(ml & nl) / len(ml) if ml else None, best))
    for key, lab in (("sim", f"{k} most similar theorems"), ("rnd", f"{k} random theorems")):
        rec = [a for a, _ in acc[key] if a is not None]
        print(f"{lab:28s} tasks {len(acc[key])} | lemma-like names of the reference proof that occur in the shown proofs: "
              f"{100 * sum(rec) / len(rec):.0f} % | tactic-sequence similarity to the closest shown proof: "
              f"{sum(b for _, b in acc[key]) / len(acc[key]):.2f}")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "eval":
        ids = set(l.strip() for l in open(a[a.index("--ids") + 1])) if "--ids" in a else None
        evaluate(os.path.abspath(a[1]), ids, int(a[a.index("--k") + 1]) if "--k" in a else 3)
    else:
        tree = os.path.abspath(a[0])
        print(neighbours(state(tree)["byid"][a[1]]["t"], tree))
