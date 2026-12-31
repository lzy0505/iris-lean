#!/usr/bin/env python3
"""Sanity check + timing: elaborate every task with its reference proof through ipcheck."""
import json, os, sys
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import iplib
tree = os.path.abspath(sys.argv[1]); jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 8
tasks = json.load(open(f"{tree}/tasks.json"))
def one(t):
    src = open(f'{tree}/{t["pkg"]}/{t["file"]}', "rb").read()
    out, pos = [], t["decl_start"]
    for (a, b), ref in zip(t["holes"], t["ref"]):
        out.append(src[pos:a].decode()); out.append(ref); pos = b
    out.append(src[pos:t["decl_end"]].decode())
    r = iplib.run_ipcheck(tree, t["pkg"], t["file"], t["module"], src[:t["decl_start"]].decode(), ["".join(out)], states=False)
    if "error" in r: return dict(id=t["id"], ok=False, err=r["error"], ms=None)
    x = r["results"][0]
    noerr = not any(m["sev"] == "error" for m in x["msgs"])
    return dict(id=t["id"], ok=x["ok"], noerr=noerr, ms=x["ms"], prefix_ms=r.get("prefixMs"), err=next((m["text"][:200] for m in x["msgs"] if m["sev"]=="error"), ""), ref_lines=t["ref_lines"])
with ThreadPoolExecutor(jobs) as ex: res = list(ex.map(one, tasks))
ok = [r for r in res if r["ok"]]
print(f"ref proofs ok: {len(ok)}/{len(res)}")
ms = sorted(r["ms"] for r in ok)
print(f"check ms: mean {sum(ms)/len(ms):.0f} median {ms[len(ms)//2]} p90 {ms[int(len(ms)*.9)]} max {ms[-1]} total {sum(ms)/1000:.0f}s")
for r in res:
    if not r["ok"]: print("FAIL", r["id"], r["err"][:160].replace("\n"," "))
json.dump(res, open(sys.argv[3] if len(sys.argv) > 3 else "/dev/null", "w"), indent=1)
