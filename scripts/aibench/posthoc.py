#!/usr/bin/env python3
"""Re-verify finished runs from their saved final.lean and (re)compute check_ms.
usage: posthoc.py TREE RESULTDIR [jobs]"""
import json, os, sys, glob, tempfile, shutil
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run
tree = os.path.abspath(sys.argv[1]); rd = sys.argv[2]; jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 6
tasks = {t["id"]: t for t in json.load(open(f"{tree}/tasks.json"))}
def one(f):
    r = json.load(open(f)); d = os.path.dirname(f)
    if r.get("infra") or not os.path.exists(f"{d}/final.lean"): return None
    t = tasks[r["id"]]
    ws = tempfile.mkdtemp(prefix="posthoc")
    try:
        dst = f"{ws}/{run.relfile(t)}"; os.makedirs(os.path.dirname(dst)); shutil.copy2(f"{d}/final.lean", dst)
        ok, why = run.verify(t, tree, ws)
        cms = run.check_ms(t, tree, open(dst, "rb").read()) if ok else None
    finally:
        shutil.rmtree(ws, ignore_errors=True)
    changed = ok != r["ok"]
    r.update(ok=ok, why="" if ok else why, proof=why if ok else "", check_ms=cms)
    r.setdefault("prep", 0.0)
    json.dump(r, open(f, "w"), indent=1)
    return (r["id"], changed, ok)
with ThreadPoolExecutor(jobs) as ex: res = [x for x in ex.map(one, glob.glob(f"{rd}/*/result.json")) if x]
print(len(res), "re-verified;", sum(c for _, c, _ in res), "changed:", [(i, o) for i, c, o in res if c])
