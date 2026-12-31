#!/usr/bin/env python3
"""Offline (no AI) evaluation: try fixed tactic scripts on every benchmark task.

usage: autoeval.py --tree TREE --cand 'iauto' [--cand ...] [--inject Iris.AIPM,...]
                   [--ids FILE] [--jobs N] [--out FILE] [--show-fail N]
Each --cand is a tactic script (use \\n for newlines) placed as the body of `by` in every hole.
"""
import argparse, json, os, sys, collections
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import iplib


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tree", required=True)
    ap.add_argument("--cand", action="append", required=True)
    ap.add_argument("--inject", default="")
    ap.add_argument("--ids")
    ap.add_argument("--jobs", type=int, default=24)
    ap.add_argument("--out")
    ap.add_argument("--timeout", type=int, default=180)
    ap.add_argument("--show-fail", type=int, default=0)
    args = ap.parse_args()
    tree = os.path.abspath(args.tree)
    tasks = json.load(open(f"{tree}/tasks.json"))
    if args.ids:
        ids = set(l.strip() for l in open(args.ids) if l.strip())
        tasks = [t for t in tasks if t["id"] in ids]
    cands = [c.replace("\\n", "\n") for c in args.cand]
    inject = [m for m in args.inject.split(",") if m]
    g = iplib.import_graph(tree)
    blocked = {m: iplib.reachable(g, m) for m in inject}

    def one(t):
        src = open(f'{tree}/{t["pkg"]}/{t["file"]}', "rb").read()
        prefix = src[:t["decl_start"]].decode()
        mods = [m for m in inject if t["module"] not in blocked[m]]
        prefix, _ = iplib.inject_import(prefix, mods)
        cs = [iplib.build_candidate(src, t, [c]) for c in cands]
        r = iplib.run_ipcheck(tree, t["pkg"], t["file"], t["module"], prefix, cs, states=False,
                              timeout=args.timeout)
        if "error" in r:
            return dict(id=t["id"], solved=None, err=r["error"])
        solved = next((i for i, x in enumerate(r["results"]) if iplib.result_ok(x, t, [cands[i]])), None)
        errs = [next((m["text"][:300] for m in x["msgs"] if m["sev"] == "error"), "") for x in r["results"]]
        return dict(id=t["id"], solved=solved, errs=errs, ref_lines=t["ref_lines"],
                    prefix_errors=len(r.get("prefixErrors", [])))

    with ThreadPoolExecutor(args.jobs) as ex:
        res = list(ex.map(one, tasks))
    n = len(res)
    ok = [r for r in res if r["solved"] is not None]
    print(f"solved {len(ok)}/{n} ({100*len(ok)/max(n,1):.1f}%)")
    print("by candidate:", dict(collections.Counter(r["solved"] for r in ok)))
    bad = [r for r in res if r.get("err") or r.get("prefix_errors")]
    if bad:
        print(f"{len(bad)} tasks with infrastructure/prefix errors, e.g.", bad[0])
    if args.show_fail:
        for r in [r for r in res if r["solved"] is None][:args.show_fail]:
            print("FAIL", r["id"], "|", (r.get("errs") or [r.get("err")])[0][:200].replace("\n", " "))
    if args.out:
        json.dump(res, open(args.out, "w"), indent=1)


if __name__ == "__main__":
    main()
