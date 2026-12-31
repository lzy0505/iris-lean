#!/usr/bin/env python3
"""sketcheval.py TREE OUT [jobs]: how far does a decisions-only proof notation get with a perfect author? (no AI)

For every task two candidates are run through the engine:
  A  `skip`                      -> the finishers alone (cheap closers, then `ibubble` without lemmas)
  B  a failing step + the reference proof
                                 -> the engine replaces everything by the finishers, `ibubble` being given the
                                    (up to 6) lemmas that the reference proof names: an oracle "lemma list" sketch
"""
import json, os, sys, textwrap, collections
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import iplib
tree = os.path.abspath(sys.argv[1]); out = sys.argv[2]; jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 6
tasks = json.load(open(f"{tree}/tasks.json"))
if os.environ.get("IDS"):
    ids = set(open(os.environ["IDS"]).read().split()); tasks = [t for t in tasks if t["id"] in ids]
def body(ref):
    r = ref[2:]
    if r.startswith("\n"):
        return textwrap.dedent(r.strip("\n"))
    first, _, rest = r.partition("\n")
    return first.strip() + ("\n" + textwrap.dedent(rest) if rest else "")
def one(t):
    src = open(f'{tree}/{t["pkg"]}/{t["file"]}', "rb").read()
    decl, holes = iplib.decl_and_holes(src, t)
    refs = [body(x) for x in t["ref"]]
    cands = [["skip" for _ in refs], ["exact no_such_lemma_zzz\n" + r for r in refs]]
    r = iplib.run_ipx(tree, t, iplib.task_prefix(tree, t, src), decl, holes, cands)
    if "error" in r:
        return dict(id=t["id"], err=r["error"][:200])
    o = dict(id=t["id"], ref_lines=t["ref_lines"], ref_chars=sum(len(x) for x in refs))
    for k, x in zip("AB", r["results"]):
        o[k] = bool(x.get("ok")); o[k + "_notes"] = x.get("notes"); o[k + "_ms"] = x.get("engineMs")
        o[k + "_script"] = x.get("scripts")
    return o
with ThreadPoolExecutor(jobs) as ex: res = list(ex.map(one, tasks))
json.dump(res, open(out, "w"), indent=1, ensure_ascii=False)
n = len(res); good = [r for r in res if "err" not in r]
a = sum(r["A"] for r in good); b = sum(r["B"] for r in good); ab = sum(r["A"] or r["B"] for r in good)
print(f"tasks {n} (engine errors {n - len(good)}): finishers alone {a} ({100*a/n:.1f}%), with the reference proof's lemma names {b} ({100*b/n:.1f}%), either {ab} ({100*ab/n:.1f}%)")
for lo, hi in [(1, 2), (3, 5), (6, 10), (11, 20), (21, 999)]:
    g = [r for r in good if lo <= r["ref_lines"] <= hi]
    if g: print(f"  reference proof {lo}-{hi} lines: {len(g)} tasks, A {sum(r['A'] for r in g)}, B {sum(r['B'] for r in g)} ({100*sum(r['B'] for r in g)/len(g):.0f}%)")
