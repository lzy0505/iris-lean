#!/usr/bin/env python3
"""ip: try candidate proof scripts for the task of this workspace (stepwise engine with repair).

  ./ip <<'EOF'          candidates separated by a line `---`; the first one that proves the
  tac...                theorem is written into the file.
  ---
  tac...
  EOF
  ./ip -s 'terms' ['other query' ..]   search declarations
"""
import json, os, re, sys, time

WS = os.path.dirname(os.path.abspath(__file__))
T = json.load(open(f"{WS}/.ip/task.json"))
# line of the `by` that opens the proof, relative to the declaration: script line k is declaration line HOLE_OFF + k
HOLE_OFF = (T["hole_lines"][0] - T["line"] + 1) if T.get("hole_lines") else 0
sys.path.insert(0, T["libdir"])
import iplib  # noqa: E402
import ipsearch  # noqa: E402

MAXSTATE = 3000


def compact_state(s, known):
    """Drop pure hypotheses already shown in the initial state."""
    out, hidden = [], 0
    for goal in s.split("\n\n"):
        res, in_pure = [], True
        for l in goal.split("\n"):
            if in_pure and l.startswith("⊢"):
                in_pure = False
            elif in_pure and l in known:
                hidden += 1
                continue
            res.append(l)
        out.append("\n".join(res))
    r = "\n\n".join(out)
    if len(r) > MAXSTATE:
        r = r[:MAXSTATE] + "\n…(truncated)"
    return r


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
        return dedent("\n".join(lines[1:]))
    if lines and lines[0].startswith("by "):
        lines[0] = lines[0][3:]
    return "\n".join(lines)


RULES = [(re.compile(r"^(\s*(?:imod|icases|ihave)\b.*?)\s+as\s+", re.M), r"\1 with "),
         (re.compile(r"^(\s*iunfold\b.*?)\s*\(at\s+([^)]*)\)", re.M), r"\1 at \2")]


def _iunfold(m):
    names = m.group(2).split()
    if len(names) < 2 or any(not re.fullmatch(r"[\w.'₀-₉!?]+", n) for n in names):
        return m.group(0)
    return m.group(1) + ", ".join(names) + (m.group(3) or "")


def normalize(c):
    for rx, rep in RULES:
        c = rx.sub(rep, c)
    # `iunfold a b` -> `iunfold a, b`;  `wp_bind (hl(e))` / `wp_bind hl(e)` -> `wp_bind e`
    c = re.sub(r"^(\s*(?:· )?iunfold )([^,\n]*?)( at .*)?$", _iunfold, c, flags=re.M)
    c = re.sub(r"^(\s*(?:· )?wp_bind )\(hl\((.*)\)\)\s*$", r"\1\2", c, flags=re.M)
    c = re.sub(r"^(\s*(?:· )?wp_bind )hl\((.*)\)\s*$", r"\1\2", c, flags=re.M)
    # Rocq habits: quoted hypothesis names / patterns;  `iexact H $$ …` is `iapply H $$ …`
    c = re.sub(r'^(\s*(?:· )?(?:i[a-z]+|wp_[a-z_]+|awp_[a-z_]+)\b.*)$',
               lambda m: re.sub(r'"([#%]?[A-Za-z_][\w\']*)"', r"\1", m.group(1)), c, flags=re.M)
    c = re.sub(r"^(\s*(?:· )?)iexact (.*\$\$.*)$", r"\1iapply \2", c, flags=re.M)
    return c


_OPENERS = ("by", "=>", "with", "first", "do", "from", ":=", "(", "⟨", "[", ",", "·")


def fix_indent(c):
    """A script whose first line starts at column 0 while every later line is shifted by the same
    amount (a pasted block): Lean would read the later lines as arguments of the first."""
    ls = c.split("\n")
    if len(ls) < 2 or not ls[0].strip() or _ind(ls[0]) != 0:
        return c
    rest = [l for l in ls[1:] if l.strip()]
    if not rest:
        return c
    m = min(_ind(l) for l in rest)
    first = ls[0].strip()
    if m == 0 or first.endswith(_OPENERS) or first.startswith(("·", ".", "|", "case ", "next", "@")):
        return c
    return "\n".join([ls[0]] + [l[m:] if l.strip() else l for l in ls[1:]])


HDR = re.compile(r"^\s*@(?:(\d+):)?(?:(\d+)([!+]?)|(\+))\s*$")


def _ind(l):
    return len(l) - len(l.lstrip(" "))


def _step(base, i):
    """(indent, end) of the step that starts on line i: a line `· tac` stands for its first tactic."""
    l = base[i]
    ind = _ind(l)
    bullet = l.lstrip(" ").startswith(("· ", ". "))
    if bullet:
        ind += 2
    j = i + 1
    while j < len(base) and (not base[j].strip() or _ind(base[j]) > ind
                             or (_ind(base[j]) == ind and base[j].lstrip().startswith("|"))):
        j += 1
    while j > i + 1 and not base[j - 1].strip():
        j -= 1
    return ind, j, bullet


def _shift(body, ind):
    body = [l for l in body]
    while body and not body[-1].strip():
        body.pop()
    first = next((l for l in body if l.strip()), None)
    if first is None:
        return []
    d = ind - _ind(first)
    if d > 0:
        return [(" " * d + l) if l.strip() else l for l in body]
    if d < 0:
        return [l[min(-d, _ind(l)):] for l in body]
    return body


def expand_cont(text, prev):
    """Edit the previous script instead of resending it.  The text is a list of sections, each headed by
      @L   replace everything from line L on        @L!  replace only the step that starts on line L
      @L+  insert after the step of line L          @+   append
    (`@k:…` refers to candidate k of the previous call).  Line numbers refer to the previous script."""
    lines = text.split("\n")
    while lines and not lines[0].strip():
        lines.pop(0)
    if not lines or not HDR.match(lines[0]):
        return None
    secs = []
    for l in lines:
        m = HDR.match(l)
        if m:
            secs.append([m, []])
        else:
            secs[-1][1].append(l)
    k = int(secs[0][0].group(1) or 1)
    if not prev or k > len(prev):
        return "\n".join(l for _, b in secs for l in b)
    base = prev[k - 1].split("\n")
    n = len(base)
    edits = []
    for m, body in secs:
        if m.group(4) or int(m.group(2)) > n:
            edits.append((n, n, body))
            continue
        i = max(int(m.group(2)) - 1, 0)
        kind = m.group(3)
        if kind == "":
            edits.append((i, n, body))
            continue
        ind, j, bullet = _step(base, i)
        body = _shift(body, ind)
        if kind == "+":
            edits.append((j, j, body))
        else:
            if bullet and body and not body[0].lstrip().startswith(("· ", ". ")):
                body[0] = base[i][:ind - 2] + "· " + body[0][ind:]
            elif bullet and body:
                # the whole bullet is replaced
                while j < n and (not base[j].strip() or _ind(base[j]) > ind - 2):
                    j += 1
                body = _shift(body, ind - 2)
            elif bullet:
                body = [base[i][:ind - 2] + "· skip"]
            edits.append((i, j, body))
    out = list(base)
    for i, j, body in sorted(edits, key=lambda e: -e[0]):
        out[i:j] = body
    return "\n".join(out)


def similar(name):
    last = name.split(".")[-1]
    r = ipsearch.search_one(T, [last], limit=4, width=200)
    return "" if r == "no match" else "similar declarations:\n" + r


def window(script, line, r=2):
    ls = script.split("\n")
    a, b = max(line - 1 - r, 0), min(line + r, len(ls))
    return "\n".join(f"{k + 1:>3}| {ls[k]}" for k in range(a, b))


def fmt(i, res, known, ncand=1, script=None):
    tag = (lambda l: f"@{l}") if ncand == 1 else (lambda l: f"@{i}:{l}")
    notes = res.get("notes") or []
    fix = f"  (auto-fixed: {'; '.join(notes)})" if notes else ""
    if res.get("ok"):
        return f"[{i}] OK{fix}"
    out = []
    if "error" in res:
        return f"[{i}] tool error: {res['error'][:300]}"
    for f in (res.get("fails") or [])[:3]:
        msg = f["msg"].strip()
        if len(msg) > 1200:
            msg = msg[:1200] + "…"
        out.append(f"[{i}] ERR L{f['line']} `{f['src'][:160]}`: {msg}")
        if f["src"].startswith("(end of this"):
            out[-1] += f"\n(add steps: {tag(f['line'])}+)"
        elif f["line"] > 1:
            out[-1] += f"\n(fix: {tag(f['line'])}! this step only, {tag(f['line'])} from here on)"
        m = re.search(r"Unknown (?:identifier|constant) `([^`]+)`", msg)
        if m:
            s = similar(m.group(1))
            if s:
                out.append(s)
        if f.get("hint"):
            out.append(f["hint"])
        if f.get("lemmas"):
            out.append("lemmas used in this line:\n" + f["lemmas"])
        if script is not None and not f["src"].startswith("(end of this") and len(out) < 4:
            out.append(window(script, f["line"]))
        if f.get("state"):
            out.append(f"state before L{f['line']}:\n{compact_state(f['state'], known)}")
    for st in res.get("open") or []:
        out.append(f"[{i}] OPEN — goals left after the last line (continue: {tag('+')}):\n{compact_state(st, known)}")
    if res.get("engineOk") and not res.get("ok"):
        cm = res.get("checkMsgs", [])
        msgs = "; ".join(f"L{m.get('line', 0) - HOLE_OFF}: {m.get('text', '')[:300]}" for m in cm)
        if cm and all(m.get("sev") == "sorry" for m in cm):
            msgs += ("\n(no `sorry` is written there: such a line makes Lean generate an equation lemma of a definition "
                     "whose own proof fields are still `sorry` — `simp only [f]`, `unfold f`, `rw [f]`; use `delta f`, "
                     "`change …` or `show …` instead)")
        out.append(f"[{i}] ERR final check failed: {msgs or 'proof uses sorry'}")
    if not out:
        out.append(f"[{i}] FAIL")
    if fix:
        out.append(f"   {fix.strip()}")
    return "\n".join(out)


def log(**kw):
    try:
        with open(f"{WS}/.ip/log.jsonl", "a") as f:
            f.write(json.dumps(kw) + "\n")
    except Exception:
        pass


def main():
    t0 = time.time()
    a = sys.argv[1:]
    if a and a[0] == "-s":
        print(ipsearch.search(T, a[1:]))
        log(kind="search", q=a[1:], dt=time.time() - t0)
        return
    text = "" if (a and a[0] == "-g") else sys.stdin.read()
    try:
        prev = json.load(open(f"{WS}/.ip/prev.json"))
    except Exception:
        prev = []
    cands, patched = [], []
    for c in split_cands(text):
        e = expand_cont(c, prev)
        patched.append(e is not None)
        cands.append(normalize(e if e is not None else fix_indent(dedent(c))))
    cands = cands or [""]
    if os.path.exists(f"{WS}/.ip/done"):
        print("DONE already: the proof is written. Stop.")
        return
    path = f'{WS}/{T["pkg"]}/{T["file"]}'
    src = open(path, "rb").read()
    prefix = src[:T["decl_start"]].decode()
    prefix, _ = iplib.inject_import(prefix, T.get("inject", []))
    decl, holes = iplib.decl_and_holes(src, T)
    scripts = [[p.strip("\n") for p in re.split(r"^\+\+\+\s*$", c, flags=re.M)] for c in cands]
    banned = [any(iplib._BANNED.search(re.sub(r"--.*", "", s)) for s in sc) for sc in scripts]
    r = iplib.daemon_call(f"{WS}/.ip", scripts, timeout=T.get("timeout", 240))
    if r is None:
        r = iplib.run_ipx(T["tree"], T, prefix, decl, holes, scripts, repair=T.get("repair", True),
                          closers=T.get("closers"), preps=T.get("preps"), alts=T.get("alts"),
                          timeout=T.get("timeout", 240), flow=bool(T.get("flow")), hints=T.get("hints") or "")
    if "error" in r:
        print("tool error:", r["error"])
        log(kind="check", n=len(cands), dt=time.time() - t0, error=r["error"])
        return
    known = set(T.get("init_pure", []))
    outs, win = [], None
    for i, res in enumerate(r["results"], 1):
        if banned[i - 1]:
            res["ok"] = False
            outs.append(f"[{i}] FAIL: sorry/admit/axioms are not allowed")
            continue
        if res.get("ok") and win is None and os.path.exists(f"{WS}/.ip/chk/req.fifo"):
            # the search ran with an extra import (the finishing tactic); the proof must hold without it
            r2 = iplib.daemon_call(f"{WS}/.ip/chk", [res["scripts"]], timeout=120, repair=False, checkOnly=True)
            x2 = ((r2 or {}).get("results") or [{}])[0]
            if r2 is not None and not x2.get("ok"):
                res["ok"] = False
                res["engineOk"] = False
                cm = x2.get("checkMsgs", [])
                msgs = "; ".join(f"L{m.get('line', 0) - HOLE_OFF}: {m.get('text', '')[:200]}" for m in cm)
                if cm and all(m.get("sev") == "sorry" for m in cm):
                    why = ("Lean reports `sorry` for these lines: they make it generate an equation lemma of a "
                           "definition whose own proof fields are still `sorry` (`simp only [f]`/`unfold f`/`rw [f]`); "
                           "use `delta f`, `change …` or `show …` there instead: ")
                else:
                    why = ("the script works only with tactics/lemmas that this file does not import "
                           "(e.g. Batteries or the search library): ")
                res.setdefault("fails", []).append(dict(
                    line=0, src="(final check)", state="",
                    msg=why + (msgs or (r2.get("error") if r2 else "") or "")))
        outs.append(fmt(i, res, known, len(cands), cands[i - 1] if patched[i - 1] else None))
        if res.get("ok") and win is None:
            win = i
    print("\n".join(outs))
    if any(c.strip() for c in cands):
        json.dump(cands, open(f"{WS}/.ip/prev.json", "w"))
    log(kind="check", n=len(cands), dt=time.time() - t0, win=win, cands=cands, raw=text, patched=patched, out="\n".join(outs),
        ms=[x.get("ms") for x in r["results"]], ems=[x.get("engineMs") for x in r["results"]],
        prefix_ms=r.get("prefixMs"), notes=[x.get("notes") for x in r["results"]])
    if win is not None:
        final = r["results"][win - 1]["scripts"]
        open(path, "wb").write(iplib.apply_fill(src, T, final))
        open(f"{WS}/.ip/done", "w").write(str(win))
        print(f"DONE: candidate {win} proves the theorem and was written to the file. Stop now.", flush=True)
        if T.get("hold"):
            time.sleep(20)  # the harness ends the session as soon as .ip/done exists


if __name__ == "__main__":
    main()
