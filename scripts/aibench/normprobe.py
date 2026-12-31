#!/usr/bin/env python3
"""normprobe.py TREE IDS [N]: run `inorm?` at the first hole of each task; print script and state (design aid)."""
import json, os, sys, subprocess, random, time
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import iplib, run
tree = os.path.abspath(sys.argv[1]); ids = [l.strip() for l in open(sys.argv[2]) if l.strip()]
N = int(sys.argv[3]) if len(sys.argv) > 3 else len(ids)
random.seed(5); random.shuffle(ids); ids = ids[:N]
byid = {t["id"]: t for t in json.load(open(f"{tree}/tasks.json"))}
env = dict(os.environ, LEAN_PATH=iplib.lean_path(tree))
def one(i):
    t = byid[i]; src = open(f'{tree}/{t["pkg"]}/{t["file"]}', "rb").read()
    a, b = t["holes"][0]
    text = (src[:a] + b"by\n  inorm?\n  trace_state\n  sorry" + src[b:t["decl_end"]]).decode()
    text, _ = iplib.inject_import(text, ["AiPM"])
    line0 = src[:a].decode().count("\n") + 1 + 1
    t0 = time.time()
    r = subprocess.run([run.LEAN, "--json", "--stdin"], input=text, env=env, capture_output=True, text=True, cwd=f'{tree}/{t["pkg"]}')
    script = state = err = None
    for l in r.stdout.split("\n"):
        if not l.startswith("{"): continue
        m = json.loads(l)
        if m["pos"]["line"] < line0 + 1: continue
        d = m["data"]
        if d.startswith("INORM_SCRIPT"): script = d[len("INORM_SCRIPT"):].strip("\n")
        elif m["severity"] == "information": state = d
        elif m["severity"] == "error": err = d
    return dict(id=i, script=script, state=state, err=err, dt=time.time() - t0)
with ThreadPoolExecutor(6) as ex: res = list(ex.map(one, ids))
json.dump(res, open("/dev/stdout" if len(sys.argv) < 5 else sys.argv[4], "w"), indent=1, ensure_ascii=False) if len(sys.argv) > 4 else None
ne = sum(1 for r in res if r["err"]); ns = sum(1 for r in res if r["script"])
print("tasks", len(res), "errors", ne, "non-empty scripts", ns)
for r in res[:int(os.environ.get("SHOW", "8"))]:
    print("=====", r["id"], "%.1fs" % r["dt"]); print("SCRIPT:\n" + str(r["script"])); print("STATE:\n" + str(r["state"])[-900:]); 
    if r["err"]: print("ERR:", r["err"][:300])
for r in res:
    if r["err"]: print("ERR", r["id"], r["err"][:160].replace("\n", " "))
