"""Baseline under the leave-one-out rule: `ref/` holds the sources with all other proofs present."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import simproofs


def extra(task, ws, tree, fields):
    simproofs.make_ref_dir(task, tree, ws)
    return {}
