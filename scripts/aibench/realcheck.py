#!/usr/bin/env python3
"""Check the final proofs of agent runs in the ORIGINAL library (all other proofs present, no `sorry`).

usage: realcheck.py TREE ORIG RUN_DIR... [--jobs N] [--out FILE] [--ids FILE]

The benchmark accepts a proof when the file elaborates in the sorried tree TREE.  This re-checks each
accepted proof in a copy of its file where every other hole has its reference proof again (that copy is
the original file, which is checked too), elaborated up to the end of the theorem (the whole file when the
declaration goes on after the hole) against the build of the original checkout ORIG.  A proof fails here if Lean reports an error or a use of `sorry`.
"""
import json, os, re, subprocess, sys, tempfile, glob
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run as R


def agent_holes(task, sorried, final):
    """The texts the agent put in the holes of its task (same segmentation as run.verify)."""
    segs, pos = [], 0
    for a, b in task["holes"]:
        segs.append(sorried[pos:a]); pos = b
    segs.append(sorried[pos:])
    p = len(segs[0]); reps = []
    for s in segs[1:-1]:
        q = final.find(s, p)
        reps.append(final[p:q]); p = q + len(s)
    reps.append(final[p:len(final) - len(segs[-1])])
    return reps


def real_text(task, infile, sorried, mine, whole=False):
    """Original text of the file up to the end of the task's declaration, with `mine` in the task's holes
    (None: the reference proofs)."""
    fills = []
    for t in infile:
        for i, (a, b) in enumerate(t["holes"]):
            own = t["id"] == task["id"]
            fills.append((a, b, mine[i] if (own and mine is not None) else t["ref"][i].encode()))
    fills.sort()
    end = len(sorried) if whole else task["holes"][-1][1]
    out, pos = [], 0
    for a, b, txt in fills:
        if a >= end:
            break
        out.append(sorried[pos:a]); out.append(txt); pos = b
    out.append(sorried[pos:end])
    return b"".join(out) + b"\n"


def lean(text, relpath, orig):
    with tempfile.TemporaryDirectory() as d:
        p = f"{d}/{relpath}"
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "wb").write(text)
        env = dict(os.environ, LEAN_PATH=R.lean_path(orig))
        try:
            r = subprocess.run([R.LEAN, "--json", relpath], cwd=d, env=env, capture_output=True, text=True, timeout=1800)
        except subprocess.TimeoutExpired:
            return ["timeout"]
    bad = []
    for line in r.stdout.splitlines():
        try:
            m = json.loads(line)
        except Exception:
            continue
        if m.get("severity") == "error" or "sorry" in m.get("data", ""):
            bad.append(f'{m.get("pos", {}).get("line", 0)}: {m.get("severity")}: {m.get("data", "")[:160]}')
    if r.returncode != 0 and not bad:
        bad.append(f"lean exit {r.returncode}: {r.stderr[:160]}")
    return bad


def main():
    a = sys.argv[1:]
    jobs = int(a[a.index("--jobs") + 1]) if "--jobs" in a else 8
    out = a[a.index("--out") + 1] if "--out" in a else None
    ids = set(l.strip() for l in open(a[a.index("--ids") + 1])) if "--ids" in a else None
    pos = [x for i, x in enumerate(a) if not x.startswith("--") and (i == 0 or a[i - 1] not in ("--jobs", "--out", "--ids"))]
    tree, orig, runs = os.path.abspath(pos[0]), os.path.abspath(pos[1]), pos[2:]
    tasks = json.load(open(f"{tree}/tasks.json"))
    byid = {t["id"]: t for t in tasks}
    byfile = {}
    for t in tasks:
        byfile.setdefault(R.relfile(t), []).append(t)
    # the refilled file is the original file
    differ = [f for f, ts in byfile.items()
              if real_text(max(ts, key=lambda t: t["holes"][-1][1]), ts, open(f"{tree}/{f}", "rb").read(), None).rstrip()
              != open(f"{orig}/{f}", "rb").read()[:10**9].rstrip()[:len(real_text(max(ts, key=lambda t: t["holes"][-1][1]), ts, open(f"{tree}/{f}", "rb").read(), None).rstrip())]]
    print(f"files with tasks: {len(byfile)}; refilled text differs from the original file in: {len(differ)} {differ[:3]}", flush=True)
    work = []
    for run in runs:
        for f in sorted(glob.glob(f"{run}/*/result.json")):
            r = json.load(open(f))
            if not r.get("ok") or (ids is not None and r["id"] not in ids):
                continue
            work.append((run, r["id"], f[:-len("result.json")] + "final.lean"))

    def one(w):
        run, tid, fin = w
        t = byid[tid]; rel = R.relfile(t)
        sorried = open(f"{tree}/{rel}", "rb").read()
        mine = agent_holes(t, sorried, open(fin, "rb").read())
        bad = lean(real_text(t, byfile[rel], sorried, mine), rel, orig)
        ctl = None
        if bad:   # is the reference proof itself clean in this setting?
            ctl = lean(real_text(t, byfile[rel], sorried, None), rel, orig)
            if ctl:   # e.g. the declaration goes on after the hole: check the whole file instead
                bad = lean(real_text(t, byfile[rel], sorried, mine, whole=True), rel, orig)
                ctl = lean(real_text(t, byfile[rel], sorried, None, whole=True), rel, orig) if bad else None
        return dict(run=run, id=tid, bad=bad, control_bad=ctl)
    with ThreadPoolExecutor(jobs) as ex:
        res = list(ex.map(one, work))
    for run in runs:
        rs = [r for r in res if r["run"] == run]
        fails = [r for r in rs if r["bad"] and not r["control_bad"]]
        intr = [r for r in rs if r["bad"] and r["control_bad"]]
        print(f"{run}: accepted proofs {len(rs)} | valid in the original library {len(rs) - len(fails) - len(intr)} | "
              f"rejected {len(fails)} | reference proof also flagged (setting, not the proof) {len(intr)}")
        for r in fails[:10]:
            print("   REJECTED", r["id"], "|", r["bad"][0][:200])
        for r in intr[:3]:
            print("   (setting)", r["id"], "|", r["control_bad"][0][:160])
    if out:
        json.dump(res, open(out, "w"), indent=1)


if __name__ == "__main__":
    main()
