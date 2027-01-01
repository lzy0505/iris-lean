import importlib.util, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
LIB = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, LIB)
spec = importlib.util.spec_from_file_location("h2hook", f"{os.path.dirname(HERE)}/h2/hook.py")
h2 = importlib.util.module_from_spec(spec); spec.loader.exec_module(h2)
import ctxpack
import simproofs

BUDGET = 12000


def cleanup(ws):
    h2.cleanup(ws)


def extra(task, ws, tree, fields):
    f = h2.extra(task, ws, tree, fields)
    try:
        f["pack"] = ctxpack.pack(task, tree, BUDGET)
    except Exception as ex:
        f["pack"] = f"(unavailable: {ex!r})"
    # leave-one-out rule: the proofs of the other theorems are visible; show the closest ones
    f["simproofs"] = simproofs.neighbours(task, tree, k=3, maxchars=1200)
    return f
