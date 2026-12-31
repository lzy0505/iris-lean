#!/usr/bin/env python3
"""Replay candidate scripts recorded in ip logs through the current engine (no AI involved).

  replay.py TREE OUT.json RESULTDIR [RESULTDIR..] [--jobs N] [--first]

Reports how many recorded candidates the engine now accepts, and clusters the remaining errors.
--first: only the candidates of the first check call of each task (first-call success estimate).
"""
import json, glob, os, re, sys, collections
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import iplib

args = [a for a in sys.argv[1:] if not a.startswith("--")]
tree, outf, dirs = os.path.abspath(args[0]), args[1], args[2:]
jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 8
if "--jobs" in sys.argv:
    dirs = [d for d in dirs if d != str(jobs)]
first = "--first" in sys.argv
T = {t["id"]: t for t in json.load(open(f"{tree}/tasks.json"))}
corpus = collections.defaultdict(list)   # id -> [(script, was_ok, callno)]
for d in dirs:
    for f in glob.glob(f"{d}/*/iplog.jsonl"):
        try:
            tid = json.load(open(os.path.dirname(f) + "/result.json"))["id"]
        except Exception:
            continue
        k = 0
        for l in open(f):
            e = json.loads(l)
            if e.get("kind") != "check" or "cands" not in e:
                continue
            k += 1
            if first and k > 1:
                break
            oks = set(int(m) for m in re.findall(r"^\[(\d+)\] OK", e.get("out", ""), re.M))
            for i, c in enumerate(e["cands"], 1):
                if c.strip() and not any(c == x[0] for x in corpus[tid]):
                    corpus[tid].append((c, i in oks, k))


def one(tid):
    t = T[tid]
    src = open(f'{tree}/{t["pkg"]}/{t["file"]}', "rb").read()
    decl, holes = iplib.decl_and_holes(src, t)
    cands = [[p.strip("\n") for p in re.split(r"^\+\+\+\s*$", c, flags=re.M)] for c, _, _ in corpus[tid]]
    r = iplib.run_ipx(tree, t, iplib.task_prefix(tree, t, src), decl, holes, cands, timeout=600)
    out = []
    for (c, was, k), x in zip(corpus[tid], r.get("results") or [{}] * len(cands)):
        err = ""
        if not x.get("ok"):
            if x.get("fails"):
                f = x["fails"][0]
                err = f'{(f["src"].split() or ["?"])[0]}: {f["msg"]}'
            elif x.get("open"):
                err = "OPEN"
            elif x.get("checkMsgs"):
                err = "CHECK " + json.dumps(x["checkMsgs"], ensure_ascii=False)[:300]
            else:
                err = "?? " + str(r.get("error", ""))[:200]
        out.append(dict(id=tid, cand=c, was=was, call=k, ok=bool(x.get("ok")), err=err, notes=x.get("notes"),
                        ms=x.get("ms"), ems=x.get("engineMs"), prof=x.get("prof"),
                        nfails=len(x.get("fails") or []), flines=[f["line"] for f in (x.get("fails") or [])]))
    return out


with ThreadPoolExecutor(jobs) as ex:
    res = [x for xs in ex.map(one, list(corpus)) for x in xs]
json.dump(res, open(outf, "w"), ensure_ascii=False, indent=1)
n = len(res)
print(f"tasks {len(corpus)} candidates {n}: ok before {sum(x['was'] for x in res)}, ok now {sum(x['ok'] for x in res)},"
      f" regressions {sum(1 for x in res if x['was'] and not x['ok'])}")
tasks_ok_before = len(set(x["id"] for x in res if x["was"] and x["call"] == 1))
tasks_ok_now = len(set(x["id"] for x in res if x["ok"] and x["call"] == 1))
print(f"tasks solved by a first-call candidate: before {tasks_ok_before}, now {tasks_ok_now} of {len(corpus)}")
bad = [x for x in res if not x["ok"]]
print(f"failed candidates {len(bad)}: errors reported per failed candidate {sum(x['nfails'] for x in bad)/max(1,len(bad)):.2f},"
      f" with 2 or more: {sum(1 for x in bad if x['nfails'] >= 2)}")
C = collections.Counter()
for x in res:
    if not x["ok"]:
        C[re.sub(r"`[^`]*`|'[^']*'", "…", x["err"].split("\n")[0])[:70]] += 1
for k, v in C.most_common(40):
    print(f"{v:4d} {k}")
N = collections.Counter()
for x in res:
    if x["ok"] and not x["was"]:
        for nt in x["notes"] or []:
            N[re.sub(r"`[^`]*`", "…", re.sub(r"L\d+", "L", nt))[:50]] += 1
print("notes on newly accepted:", N.most_common(10))
