#!/usr/bin/env python3
"""Validate the ipx engine: run every reference proof through it (no repairs)."""
import json, os, sys, textwrap
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import iplib
tree = os.path.abspath(sys.argv[1]); jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 8
repair = len(sys.argv) > 4 and sys.argv[4] == "repair"
# TRANS=1: translate the reference proofs to the flow notation first (run with IPX_FLOW=1)
TRANS = bool(os.environ.get("TRANS")); NOCLOSE = bool(os.environ.get("NOCLOSE"))
import flowtrans
tasks = json.load(open(f"{tree}/tasks.json"))
if os.environ.get("IDS"):
    _ids=set(open(os.environ["IDS"]).read().split("\n")); tasks=[t for t in tasks if t["id"] in _ids]
def body(ref):
    assert ref.startswith("by")
    r = ref[2:]
    if r.startswith("\n"):
        return textwrap.dedent(r.strip("\n"))
    first, _, rest = r.partition("\n")
    return first.strip() + ("\n" + textwrap.dedent(rest) if rest else "")
def one(t):
    src = open(f'{tree}/{t["pkg"]}/{t["file"]}', "rb").read()
    decl, holes = iplib.decl_and_holes(src, t)
    scripts = [body(x) for x in t["ref"]]
    ntr = 0
    if TRANS:
        tr = [flowtrans.translate(x) for x in scripts]
        scripts = [x for x, _ in tr]; ntr = sum(k for _, k in tr)
    r = iplib.run_ipx(tree, t, iplib.task_prefix(tree, t, src), decl, holes, [scripts], repair=repair,
                      closers=[] if NOCLOSE else None)
    if "error" in r: return dict(id=t["id"], eng=False, ok=False, err=r["error"][:300])
    x = r["results"][0]
    err = ""
    if x.get("fails"): err = f'L{x["fails"][0]["line"]} {x["fails"][0]["src"][:60]}: {x["fails"][0]["msg"][:200]}'
    elif x.get("open"): err = "OPEN " + x["open"][0][-200:]
    elif x.get("checkMsgs"): err = "CHECK " + json.dumps(x["checkMsgs"], ensure_ascii=False)[:300]
    return dict(id=t["id"], eng=x.get("engineOk"), ok=x.get("ok"), ms=x.get("ms"), ems=x.get("engineMs"), err=err, notes=x.get("notes"), allow=t.get("allow_sorry_warn"), prof=x.get("prof"), ntr=ntr,
                script=scripts[0] if ntr else None, out=(x.get("scripts") or [None])[0] if ntr else None)
with ThreadPoolExecutor(jobs) as ex: res = list(ex.map(one, tasks))
print("engineOk", sum(bool(r["eng"]) for r in res), "ok", sum(bool(r["ok"]) for r in res), "of", len(res))
for r in res:
    if not r["eng"] or not (r["ok"] or r.get("allow")): print("DIFF", r["id"], r["eng"], r["ok"], "|", r["err"].replace("\n", " ")[:260])
json.dump(res, open(sys.argv[3] if len(sys.argv) > 3 else "/dev/null", "w"), indent=1)
