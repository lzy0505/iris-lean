#!/usr/bin/env python3
"""ip: try candidate proof scripts for the task of this workspace.

  ./ip <<'EOF'          candidates separated by a line `---`; first one that proves the
  tac...                theorem is written into the file.
  ---
  tac...
  EOF
  ./ip -s PAT [PAT..]   search declarations (name/signature substring, all PATs must match)
  ./ip -g               show the initial goal
"""
import json, os, re, sys

WS = os.path.dirname(os.path.abspath(__file__))
T = json.load(open(f"{WS}/.ip/task.json"))
sys.path.insert(0, T["libdir"])
import iplib  # noqa: E402

MAXSTATE = 3500


def compact_state(s, known):
    """Drop pure hypotheses already shown in the initial state."""
    out = []
    hidden = 0
    for goal in s.split("\n\n"):
        lines = goal.split("\n")
        res = []
        in_pure = True
        for l in lines:
            if in_pure and (l.startswith("⊢") or l.startswith("case ")):
                if l.startswith("⊢"):
                    in_pure = False
                res.append(l)
                continue
            if in_pure and l in known:
                hidden += 1
                continue
            res.append(l)
        out.append("\n".join(res))
    r = "\n\n".join(out)
    if hidden:
        r = "(theorem context hidden)\n" + r
    if len(r) > MAXSTATE:
        r = r[:MAXSTATE] + "\n…(truncated)"
    return r


def fmt_result(i, res, cand_line0, script_lines, known):
    """cand_line0: absolute line number of script line 1 minus 1."""
    if res["ok"]:
        return f"[{i}] OK"
    out = []
    errs = [m for m in res["msgs"] if m["sev"] == "error"]
    states = {s["eline"]: s for s in res.get("states", [])}
    if not errs:
        return f"[{i}] FAIL: uses sorry"
    for k, m in enumerate(errs[:3]):
        rel = m["line"] - cand_line0
        txt = m["text"].strip()
        if txt.startswith("unsolved goals"):
            st = txt[len("unsolved goals"):].strip("\n")
            where = "at end" if rel <= 0 else f"L{rel}"
            out.append(f"[{i}] OPEN ({where}): unsolved goals\n{compact_state(st, known)}")
            continue
        src = script_lines[rel - 1].strip() if 1 <= rel <= len(script_lines) else ""
        if len(txt) > 1500:
            txt = txt[:1500] + "…"
        out.append(f"[{i}] ERR L{rel} `{src}`: {txt}")
        st = states.get(m["line"])
        if st and st["state"].strip() and st["state"] not in txt:
            srel = st["line"] - cand_line0
            out.append(f"state before L{srel}:\n{compact_state(st['state'], known)}")
    if len(errs) > 3:
        out.append(f"(+{len(errs) - 3} more errors)")
    return "\n".join(out)


def split_cands(text):
    cands, cur = [], []
    for l in text.split("\n"):
        if l.strip() == "---":
            cands.append("\n".join(cur)); cur = []
        else:
            cur.append(l)
    cands.append("\n".join(cur))
    return [c.strip("\n") for c in cands if c.strip()]


def dedent(c):
    lines = c.split("\n")
    ind = min((len(l) - len(l.lstrip(" ")) for l in lines if l.strip()), default=0)
    lines = [l[ind:] if l.strip() else "" for l in lines]
    if lines and lines[0].strip() == "by":
        lines = lines[1:]
        return dedent("\n".join(lines))
    if lines and lines[0].startswith("by "):
        lines[0] = lines[0][3:]
    return "\n".join(lines)


def check(cands, states=True):
    path = f'{WS}/{T["pkg"]}/{T["file"]}'
    src = open(path, "rb").read()
    prefix = src[:T["decl_start"]].decode()
    nlines_prefix = prefix.count("\n")
    prefix2, nadd = iplib.inject_import(prefix, T.get("inject", []))
    texts, line0s = [], []
    for c in cands:
        parts = [p.strip("\n") for p in re.split(r"^\+\+\+\s*$", c, flags=re.M)]
        texts.append(iplib.build_candidate(src, T, parts))
        head = src[T["decl_start"]:T["holes"][0][0]].decode()
        # script line 1 is the line after `by`
        line0s.append(nlines_prefix + nadd + head.count("\n") + 1)
    r = iplib.run_ipcheck(T["tree"], T["pkg"], T["file"], T["module"], prefix2, texts, states=states,
                          timeout=T.get("timeout", 240))
    return r, line0s, src


def write_proof(src, cand):
    parts = [p.strip("\n") for p in re.split(r"^\+\+\+\s*$", cand, flags=re.M)]
    open(f'{WS}/{T["pkg"]}/{T["file"]}', "wb").write(iplib.apply_fill(src, T, parts))


def log(**kw):
    try:
        with open(f"{WS}/.ip/log.jsonl", "a") as f:
            f.write(json.dumps(kw) + "\n")
    except Exception:
        pass


def main():
    import time
    t0 = time.time()
    a = sys.argv[1:]
    if a and a[0] == "-s":
        import ipsearch
        print(ipsearch.search(T, a[1:]))
        log(kind="search", q=a[1:], dt=time.time() - t0)
        return
    if a and a[0] == "-g":
        print(T.get("init_state", ""))
        return
    text = sys.stdin.read()
    cands = [dedent(c) for c in split_cands(text)]
    if not cands:
        print("no candidate given; pass tactic scripts on stdin (separated by `---`)")
        return
    if os.path.exists(f"{WS}/.ip/done"):
        print("DONE already: the proof is written. Stop.")
        return
    r, line0s, src = check(cands)
    if "error" in r:
        print("tool error:", r["error"])
        return
    known = set(T.get("init_pure", []))
    outs = []
    win = None
    for i, (c, res) in enumerate(zip(cands, r["results"]), 1):
        good = iplib.result_ok(res, T, [c])
        res["ok"] = good
        if not good and not any(m["sev"] == "error" for m in res["msgs"]):
            outs.append(f"[{i}] FAIL: proof uses sorry/admit or a banned construct")
        else:
            outs.append(fmt_result(i, res, line0s[i - 1], c.split("\n"), known))
        if good and win is None:
            win = i
    print("\n".join(outs))
    log(kind="check", n=len(cands), dt=time.time() - t0, win=win, ms=[x.get("ms") for x in r["results"]],
        prefix_ms=r.get("prefixMs"), cands=cands, out="\n".join(outs))
    if win is not None:
        write_proof(src, cands[win - 1])
        open(f"{WS}/.ip/done", "w").write(str(win))
        print(f"DONE: candidate {win} proves the theorem and was written to the file. Stop now.")


if __name__ == "__main__":
    main()
