#!/usr/bin/env python3
"""Re-check `sub` results that the final check rejected for a reason that was the check's fault
(default: "prefix changed", i.e. a proof that starts on the line after `:=` and so drops the blank after it; see run.verify).

  subreverify.py TREE TRANSCRIPT_DIR RUN_DIR... [--why TEXT]

The stop rule is replayed: the subagent's edits of the task file are applied one by one to the original
file and each state is checked (for edits made through the shell: the final file, at the last tool call that
wrote the proof); the session stops at the first state that verifies (time of that edit's
result + the time the check took), exactly as the live watcher would have done.  subusage.py must be run
again afterwards (this script calls it)."""
import json, os, re, subprocess, sys, tempfile, time, glob
import run, subusage

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    args = sys.argv[1:]
    why = "prefix changed"
    if "--why" in args:
        i = args.index("--why"); why = args[i + 1]; del args[i:i + 2]
    tree, tdir, runs = args[0], args[1], args[2:]
    tasks = {t["id"]: t for t in json.load(open(f"{tree}/tasks.json"))}
    for rd in runs:
        for rf in sorted(glob.glob(f"{rd}/*/result.json")):
            r = json.load(open(rf))
            if r.get("ok") or r.get("agent") != "sub" or not (r.get("why") or "").startswith(why):
                continue
            task = tasks[r["id"]]; rel = run.relfile(task)
            es = subusage.load(f"{tdir}/{r['transcript']}")
            res_ts = {}
            for e in es:
                c = (e.get("message") or {}).get("content")
                if e.get("type") == "user" and isinstance(c, list):
                    for x in c:
                        if x.get("type") == "tool_result":
                            res_ts[x.get("tool_use_id")] = subusage.ts(e["timestamp"])
            cur = open(f"{tree}/{rel}").read(); hit = None
            with tempfile.TemporaryDirectory() as ws:
                os.makedirs(os.path.dirname(f"{ws}/{rel}"), exist_ok=True)
                for e in es:
                    if e.get("type") != "assistant":
                        continue
                    for c in (e.get("message") or {}).get("content") or []:
                        if c.get("type") != "tool_use" or c.get("name") not in ("Edit", "Write"):
                            continue
                        inp = c.get("input") or {}
                        if not str(inp.get("file_path", "")).endswith(rel) or c["id"] not in res_ts:
                            continue
                        if c["name"] == "Write":
                            cur = inp.get("content", "")
                        elif inp.get("old_string", "") in cur:
                            cur = (cur.replace(inp["old_string"], inp.get("new_string", "")) if inp.get("replace_all")
                                   else cur.replace(inp["old_string"], inp.get("new_string", ""), 1))
                        open(f"{ws}/{rel}", "w").write(cur)
                        t = time.time(); ok, msg = run.verify(task, tree, ws); dt = time.time() - t
                        if ok:
                            hit = (res_ts[c["id"]] + dt, msg, cur); break
                    if hit:
                        break
                if not hit:
                    # the file was edited through the shell: check the final file, and take as the moment it
                    # was in place the last tool call whose input holds the first line of the accepted proof
                    final = open(f"{os.path.dirname(rf)}/final.lean").read()
                    open(f"{ws}/{rel}", "w").write(final)
                    t = time.time(); ok, msg = run.verify(task, tree, ws); dt = time.time() - t
                    key = next((l.strip() for l in (msg or "").splitlines() if l.strip()), None) if ok else None
                    when = None
                    for e in es:
                        if e.get("type") != "assistant":
                            continue
                        for c in (e.get("message") or {}).get("content") or []:
                            if c.get("type") == "tool_use" and c["id"] in res_ts and key and key in "".join(
                                    str(v) for v in (c.get("input") or {}).values()):
                                when = res_ts[c["id"]]
                    if ok and when:
                        hit = (when + dt, msg, final)
            if not hit:
                print(f"still rejected: {r['id']}"); continue
            t_stop, proof, final = hit
            same = final == open(f"{os.path.dirname(rf)}/final.lean").read()
            r.update(ok=True, why="", proof=proof, killed=True, reverified=why, wall_runner=t_stop - r["t0_abs"],
                     check_ms=run.check_ms(task, tree, final.encode()))
            json.dump(r, open(rf, "w"), indent=1)
            print(f"accepted on replay: {r['id']} (stops {t_stop - r['t0_abs']:.1f}s after start; final file same: {same})")
    subusage.main_args(tdir, runs)


if __name__ == "__main__":
    main()
