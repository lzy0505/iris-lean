import importlib.util, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
LIB = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, LIB)
spec = importlib.util.spec_from_file_location("h2hook", f"{os.path.dirname(HERE)}/h2/hook.py")
h2 = importlib.util.module_from_spec(spec); spec.loader.exec_module(h2)
import ctxpack

BUDGET = 12000


def cleanup(ws):
    h2.cleanup(ws)


def extra(task, ws, tree, fields):
    """h8 with the flow notation: flat start state, `use`/`get`/`flat` steps, resource-flow error notes"""
    # the notation's syntax comes from a package that imports the proof mode: files the proof mode itself is
    # built from cannot import it and are done in the classic notation (prompt of arm h8)
    import iplib
    flow = task["module"] not in iplib.reachable(h2.graph(tree), "AiPM")
    f = h2.extra(task, ws, tree, fields, flow=flow)
    if not flow:
        f["_prompt"] = "prompt_classic.txt"
    try:
        f["pack"] = ctxpack.pack(task, tree, BUDGET)
    except Exception as ex:
        f["pack"] = f"(unavailable: {ex!r})"
    return f
