import json, os, shutil, sys
HERE = os.path.dirname(os.path.abspath(__file__))
LIB = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, LIB)
import iplib

INJECT = []


def init_state(task, tree, inject):
    src = open(f'{tree}/{task["pkg"]}/{task["file"]}', "rb").read()
    prefix = src[:task["decl_start"]].decode()
    prefix, _ = iplib.inject_import(prefix, inject)
    c = iplib.build_candidate(src, task, ["skip"])
    r = iplib.run_ipcheck(tree, task["pkg"], task["file"], task["module"], prefix, [c], states=False)
    try:
        for m in r["results"][0]["msgs"]:
            if m["sev"] == "error" and m["text"].startswith("unsolved goals"):
                return m["text"][len("unsolved goals"):].strip("\n")
    except Exception:
        pass
    return ""


def extra(task, ws, tree, fields, inject=INJECT, armdir=HERE):
    g = iplib.import_graph(tree)
    inj = [m for m in inject if task["module"] not in iplib.reachable(g, m)]
    st = init_state(task, tree, inj)
    pure = [l for l in st.split("\n\n")[0].split("\n") if not l.startswith("⊢")] if st else []
    os.makedirs(f"{ws}/.ip", exist_ok=True)
    json.dump(dict(tree=tree, libdir=LIB, pkg=task["pkg"], file=task["file"], module=task["module"],
                   decl_start=task["decl_start"], holes=task["holes"], line=task["line"], decl_end=task["decl_end"], allow_sorry_warn=task.get("allow_sorry_warn", False), inject=inj, init_state=st,
                   init_pure=pure), open(f"{ws}/.ip/task.json", "w"))
    shutil.copy2(f"{LIB}/ip_v1.py", f"{ws}/ip")
    os.chmod(f"{ws}/ip", 0o755)
    return dict(state=st, cheatsheet=open(f"{armdir}/cheatsheet.txt").read())
