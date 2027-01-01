#!/usr/bin/env python3
"""Operator helper for `--agent sub` runs (see agents.Sub).

  subbatch.py start  TREE OUT_PREFIX IDS ARM...   start run.py for each arm on IDS, wait until every task is
                                                  ready, print one line per subagent to spawn: ARM OUTDIR WS
  subbatch.py finish OUT_PREFIX IDS TRANSCRIPTS ARM...   mark the subagents as returned, wait for the results
                                                  and fill in usage from the transcripts

OUT_PREFIX_<ARM> is the run directory of an arm."""
import json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))


def safe(tid):
    return re.sub(r"[^A-Za-z0-9_.-]", "_", tid)


def ids(path):
    return [l.strip() for l in open(path) if l.strip()]


def main():
    mode = sys.argv[1]
    if mode == "start":
        tree, pre, idf, arms = sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:]
        T = ids(idf)
        for a in arms:
            for t in T:
                for f in ("ready", "subdone"):
                    try:
                        os.unlink(f"{pre}_{a}/{safe(t)}/{f}")
                    except OSError:
                        pass
            log = open(f"{pre}_{a}.log", "a")
            subprocess.Popen(["python3", f"{HERE}/run.py", "--arm", a, "--agent", "sub", "--tree", tree,
                              "--out", f"{pre}_{a}", "--ids", idf, "--jobs", str(len(T)), "--timeout", "1500"],
                             stdout=log, stderr=log, start_new_session=True)
        want = [(a, t) for a in arms for t in T]
        t0 = time.time()
        while time.time() - t0 < 300:
            if all(os.path.exists(f"{pre}_{a}/{safe(t)}/ready") or os.path.exists(f"{pre}_{a}/{safe(t)}/result.json")
                   for a, t in want):
                break
            time.sleep(0.5)
        for a, t in want:
            od = f"{pre}_{a}/{safe(t)}"
            if os.path.exists(f"{od}/ready"):
                print(a, od, json.load(open(f"{od}/ready"))["ws"])
            else:
                print("# not ready:", a, t)
    else:
        pre, idf, tdir, arms = sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5:]
        T = ids(idf)
        for a in arms:
            for t in T:
                od = f"{pre}_{a}/{safe(t)}"
                if os.path.isdir(od):
                    open(f"{od}/subdone", "w").write("1")
        t0 = time.time()
        while time.time() - t0 < 240:
            if all(os.path.exists(f"{pre}_{a}/{safe(t)}/result.json") for a in arms for t in T):
                break
            time.sleep(0.5)
        time.sleep(1)
        subprocess.run(["python3", f"{HERE}/subusage.py", tdir] + [f"{pre}_{a}" for a in arms])
        for a in arms:
            for t in T:
                try:
                    r = json.load(open(f"{pre}_{a}/{safe(t)}/result.json"))
                except OSError:
                    print(a, t, "NO RESULT"); continue
                u = r["usage"]
                print(f"{a:4s} {'OK  ' if r['ok'] else 'FAIL'} wall={r['wall']:.0f}s calls={r.get('ncalls')} in={u['input_tokens']}"
                      f" cached={u['cached_input_tokens']} out={u['output_tokens']} late={r.get('late_calls')} {t[-40:]}")


if __name__ == "__main__":
    main()
