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
    # hints on failing apply steps: lemmas that apply to the goal ("s"), where lemma and goal differ ("e")
    f = h2.extra(task, ws, tree, fields, hints=os.environ.get("AIBENCH_HINTS", "se"))
    try:
        f["pack"] = ctxpack.pack(task, tree, BUDGET)
    except Exception as ex:
        f["pack"] = f"(unavailable: {ex!r})"
    return f
