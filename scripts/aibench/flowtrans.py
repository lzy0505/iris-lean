#!/usr/bin/env python3
"""Translate classic IPM scripts into the flow notation (`use`/`get`/`flat`), line by line, where a line has a
direct counterpart.  Used to validate the flow steps without AI: flowtrans.translate(script) -> (script', n)."""
import re

_BAD = re.compile(r"[-_$>|*(]|//|!")


def _split(s):
    """split on spaces/commas outside brackets"""
    out, cur, d = [], "", 0
    for ch in s:
        if ch in "([⟨{":
            d += 1
        elif ch in ")]⟩}":
            d -= 1
        if d == 0 and ch == " ":
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        out.append(cur)
    return out


def names_of(pats):
    """flat name list of an intro/cases pattern list, None if it uses anything but names, %x, #, ⟨⟩"""
    names = []
    for tok in re.split(r"[\s,⟨⟩]+", pats.strip()):
        if not tok:
            continue
        tok = tok.lstrip("#%")
        if not tok or tok == "rfl" or _BAD.search(tok) or not re.fullmatch(r"[^\W\d][\w']*", tok):
            return None
        names.append(tok)
    return names


def specs_of(s):
    if s is None:
        return []
    toks = _split(s.strip())
    for t in toks:
        if not (re.fullmatch(r"[^\W\d][\w']*", t) or t.startswith("%") or (t.startswith("[") and t.endswith("]"))):
            return None
    if " as " in s:
        return None
    return toks


def _mk(kw, term, specs, names):
    if " : " in term or specs is None or names is None:
        return None
    r = f"{kw} {term}"
    if specs:
        r += " : " + " ".join(specs)
    if names:
        r += " as " + " ".join(names)
    return r


def line(l):
    m = re.match(r"^(\s*(?:· )?)(.*)$", l)
    pre, t = m.group(1), m.group(2)
    r = None
    if "<;>" in t or ";" in t or re.fullmatch(r"ihave ([^:]+?) := [\w']+", t):
        return l, 0
    if (m := re.fullmatch(r"iintro (.+)", t)):
        n = names_of(m.group(1))
        r = "flat " + " ".join(n) if n else None
    elif (m := re.fullmatch(r"icases ([\w']+) with (.+)", t)):
        r = _mk("get", m.group(1), [], names_of(m.group(2)))
    elif (m := re.fullmatch(r"imod (.+?)(?: \$\$ (.+?))? with (.+)", t)):
        r = _mk("get", m.group(1), specs_of(m.group(2)), names_of(m.group(3)))
    elif (m := re.fullmatch(r"ihave ([^:]+?) := (.+?)(?: \$\$ (.+))?", t)):
        r = _mk("get", m.group(2), specs_of(m.group(3)), names_of(m.group(1)))
    elif (m := re.fullmatch(r"iapply (.+?)(?: \$\$ (.+))?", t)):
        r = _mk("use", m.group(1), specs_of(m.group(2)), [])
    elif (m := re.fullmatch(r"wp_apply (.+?)(?: \$\$ (.+?))?(?: with (.+))?", t)):
        r = _mk("use", m.group(1), specs_of(m.group(2)), names_of(m.group(3)) if m.group(3) else [])
    return (pre + r, 1) if r else (l, 0)


def translate(script):
    out, n = [], 0
    ls = script.split("\n")
    ind = lambda l: len(l) - len(l.lstrip(" "))
    for i, l in enumerate(ls):
        nxt = next((x for x in ls[i + 1:] if x.strip()), None)
        body_col = ind(l) + (2 if l.lstrip().startswith("· ") else 0)
        if nxt is not None and ind(nxt) > body_col:   # continued on the next line
            out.append(l)
            continue
        l2, k = line(l)
        out.append(l2); n += k
    return "\n".join(out), n


if __name__ == "__main__":
    import sys
    s, n = translate(sys.stdin.read())
    print(s)
