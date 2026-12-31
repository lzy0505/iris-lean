import json, os, shutil, sys
HERE = os.path.dirname(os.path.abspath(__file__))
LIB = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, LIB)
import iplib

INJECT = []
_G = {}


def graph(tree):
    if tree not in _G:
        _G[tree] = iplib.import_graph(tree)
    return _G[tree]


_D = {}


def init_state(task, tree, inject, ws=None, daemon=True, flow=False, **kw):
    # flow notation: the state shown is the one the tool's introduction leaves (a script that does nothing)
    probe = [["skip"]] if flow else [[""]]
    popts = dict(repair=False, closers=[]) if flow else dict(repair=False)
    if flow:
        kw["flow"] = True
    src = open(f'{tree}/{task["pkg"]}/{task["file"]}', "rb").read()
    prefix = src[:task["decl_start"]].decode()
    prefix, _ = iplib.inject_import(prefix, inject)
    decl, holes = iplib.decl_and_holes(src, task)
    if daemon and ws:
        p, hdr = iplib.start_daemon(tree, task, prefix, decl, holes, f"{ws}/.ip", **kw)
        _D[ws] = p
        if inject:
            # a second engine without the injected import: the final proof is checked in the environment
            # the file really has (started once the main one is ready; it elaborates while the session starts)
            pc, _ = iplib.start_daemon(tree, task, src[:task["decl_start"]].decode(), decl, holes, f"{ws}/.ip/chk",
                                       repair=False, closers=[], preps=[], alts={}, block=False)
            _D[ws + "#chk"] = pc
        r = iplib.daemon_call(f"{ws}/.ip", probe, **popts) if hdr is not None else None
    else:
        r = None
    if r is None:
        r = iplib.run_ipx(tree, task, prefix, decl, holes, probe, flow=flow, **popts)
    try:
        return "\n\n".join(r["results"][0]["open"])
    except Exception:
        return ""


def cleanup(ws):
    for k in (ws, ws + "#chk"):
        p = _D.pop(k, None)
        if p is not None:
            try:
                p.kill(); p.wait(timeout=5)
            except Exception:
                pass


def cheatsheet(task, tree, armdir=HERE):
    c = open(f"{HERE}/cheat_core.txt").read()
    if "Iris.HeapLang.ProofMode" in iplib.reachable(graph(tree), task["module"]):
        c += open(f"{HERE}/cheat_wp.txt").read()
    return c.rstrip("\n")


def extra(task, ws, tree, fields, inject=INJECT, armdir=HERE, taskcfg=None, flow=False, cheat=None, hints=""):
    g = graph(tree)
    inject = inject or iplib.default_inject(tree, flow=flow)
    inj = [m for m in inject if task["module"] not in iplib.reachable(g, m)]
    os.makedirs(f"{ws}/.ip", exist_ok=True)
    st = init_state(task, tree, inj, ws=ws, flow=flow, **({"hints": hints} if hints else {}))
    pure = [l for l in st.split("\n\n")[0].split("\n") if not l.startswith("⊢")] if st else []
    os.makedirs(f"{ws}/.ip", exist_ok=True)
    cfg = dict(tree=tree, libdir=LIB, pkg=task["pkg"], file=task["file"], module=task["module"],
               decl_start=task["decl_start"], holes=task["holes"], line=task["line"], decl_end=task["decl_end"],
               allow_sorry_warn=task.get("allow_sorry_warn", False), inject=inj, init_state=st, init_pure=pure,
               hole_lines=task.get("hole_lines"), flow=flow, hints=hints,
               hold=True)
    cfg.update(taskcfg or {})
    json.dump(cfg, open(f"{ws}/.ip/task.json", "w"))
    shutil.copy2(f"{LIB}/ip.py", f"{ws}/ip")
    os.chmod(f"{ws}/ip", 0o755)
    multi = ""
    if len(task["holes"]) > 1:
        multi = (f"\nThis declaration has {len(task['holes'])} `by sorry` holes: a candidate gives one script per hole, "
                 "in order, separated by a line `+++`.\n")
    return dict(state=st, cheatsheet=(cheat or cheatsheet)(task, tree), multi=multi)
