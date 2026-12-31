#!/usr/bin/env python3
"""hinteval.py TREE RUN_DIR... [--jobs N] [--out FILE] [--show K]

No-AI measurement of the hints for failing apply steps (IPX_HINTS: lemma suggestions, mismatch explanations):
re-runs every failed check logged by agent runs with the hints on and reports how often a hint is produced,
how often a suggested lemma is one the agent went on to use in its winning script (and had not written in
the failing one), and the engine time with and without hints."""
import json, sys, os, re, glob, collections, statistics as st
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import iplib

APPLY = re.compile(r"\s*(?:· )*(iapply|wp_apply|twp_apply|iexact|icases|imod|ispecialize|ihave|use|get)\b")
MODE = "se"
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_.'!?]*")


def names(text):
    out = set()
    for w in WORD.findall(text):
        out.add(w.split(".")[-1] if not w.endswith((".mp", ".mpr")) else w.split(".")[-2])
    return out


def main():
    a = sys.argv[1:]
    global MODE
    jobs, out, show = 8, None, 12
    for k in ("--jobs", "--out", "--show", "--mode"):
        if k in a:
            i = a.index(k); v = a[i + 1]; del a[i:i + 2]
            if k == "--jobs": jobs = int(v)
            elif k == "--out": out = v
            elif k == "--mode": MODE = v
            else: show = int(v)
    tree, dirs = a[0], a[1:]
    T = {t["id"]: t for t in json.load(open(tree + "/tasks.json"))}
    items = []
    for d in dirs:
        for f in sorted(glob.glob(d + "/*/iplog.jsonl")):
            tid = json.load(open(os.path.dirname(f) + "/result.json"))["id"]
            cs = [json.loads(l) for l in open(f)]
            cs = [c for c in cs if c.get("kind") == "check" and c.get("cands")]
            win = [c for c in cs if c.get("win") is not None]
            wins = win[-1]["cands"][win[-1]["win"] - 1] if win else ""
            for c in cs:
                if c.get("win") is None:
                    items.append((tid, c["cands"][0], wins))

    def one(it):
        tid, cand, wins = it
        t = T[tid]
        src = open(f'{tree}/{t["pkg"]}/{t["file"]}', "rb").read()
        decl, holes = iplib.decl_and_holes(src, t)
        pre = iplib.task_prefix(tree, t, src)
        res = {}
        for mode in ("", MODE):
            try:
                r = iplib.run_ipx(tree, t, pre, decl, holes, [[cand]], hints=mode)
                res[mode] = (r.get("results") or [{}])[0]
            except Exception as e:
                res[mode] = {"error": str(e)}
        return tid, cand, wins, res

    with ThreadPoolExecutor(jobs) as ex:
        R = list(ex.map(one, items))
    n = len(R); C = collections.Counter(); ems = {"": [], MODE: []}; rows = []
    for tid, cand, wins, res in R:
        x = res[MODE]
        for m in ems:
            if "engineMs" in res[m]: ems[m].append(res[m]["engineMs"])
        if x.get("ok"):
            C["ok now"] += 1; continue
        fs = x.get("fails") or []
        if not fs:
            C["no error line"] += 1; continue
        f = fs[0]
        h = f.get("hint") or ""
        isapp = bool(APPLY.match(f["src"]))
        C["first error on an apply step" if isapp else "first error on another step"] += 1
        if not isapp and not h: continue
        expl = "\n".join(l for l in h.split("\nlemmas that apply")[0].split("\n")) if h and not h.startswith("lemmas that apply") else ""
        sugg = h.split("lemmas that apply to this goal")[1] if "lemmas that apply to this goal" in h else ""
        if expl: C["  with an explanation"] += 1
        if sugg:
            C["  with suggestions"] += 1
            sn = set()
            for l in sugg.split("\n")[1:]:
                m = WORD.search(l.strip())
                if m: sn.add(m.group(0).strip(".").split(".")[-1])
            new = (sn & names(wins)) - names(cand)
            if new: C["    a suggested lemma is in the winning script (not in the failing one)"] += 1
            if "this step applies" in sugg: C["    with a bridge lemma"] += 1
        if not h: C["  no hint (apply step)"] += 1
        rows.append(dict(id=tid, src=f["src"], msg=f["msg"][:300], hint=h, cand=cand, win=wins))
    print("failed checks replayed:", n)
    for k, v in C.items(): print("%5d  %s" % (v, k))
    for m in ems:
        if ems[m]: print("engine ms per check, hints=%r: mean %.0f median %.0f" % (m, st.mean(ems[m]), st.median(ems[m])))
    if out: json.dump(rows, open(out, "w"), indent=1)
    for r in rows[:show]:
        print("==", r["id"], "|", r["src"][:110]); print("   MSG:", r["msg"][:200].replace("\n", " "))
        print("   HINT:", (r["hint"] or "(none)").replace("\n", "\n         "))


if __name__ == "__main__":
    main()
