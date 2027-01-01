#!/usr/bin/env python3
"""Stand-in session for the `sub` agent back end (see agents.Sub): announce that the task is ready for a
subagent and wait until the operator marks the subagent as finished (run.py kills this process earlier
when its stop rule fires)."""
import json, os, sys, time

outdir, ws = sys.argv[1], sys.argv[2]
sys.stdin.read()
for f in ("subdone",):
    if os.path.exists(f"{outdir}/{f}"):
        os.unlink(f"{outdir}/{f}")
json.dump(dict(t=time.time(), ws=ws), open(f"{outdir}/ready", "w"))
while not os.path.exists(f"{outdir}/subdone"):
    time.sleep(0.1)
