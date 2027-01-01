"""Baseline with the prompt information of the AI mode (proof state at the sorry, tactic cheat sheet, context
pack) but without the proof tool: the agent edits the file and checks it with `./lean-check`."""
import importlib.util, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
LIB = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, LIB)
spec = importlib.util.spec_from_file_location("h2hook", f"{os.path.dirname(HERE)}/h2/hook.py")
h2 = importlib.util.module_from_spec(spec); spec.loader.exec_module(h2)
import ctxpack

BUDGET = 12000


def extra(task, ws, tree, fields):
    st = h2.init_state(task, tree, [], ws=None, daemon=False)
    try:
        pack = ctxpack.pack(task, tree, BUDGET)
    except Exception as ex:
        pack = f"(unavailable: {ex!r})"
    return dict(state=st, cheatsheet=h2.cheatsheet(task, tree), pack=pack)
