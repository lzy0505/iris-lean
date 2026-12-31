#!/usr/bin/env python3
"""Tail-replacement evaluation of a finisher tactic (default: `iauto`).

For every benchmark task take the reference proof and build modified proofs in which a trailing
piece of bookkeeping is replaced by one call of the finisher:

  top-k  (k = 1, 2, 3)  the last k lines of the proof, provided all of them are single-line tactics
                        at the base indentation of the proof and at least one line remains;
  bullet                for every `·` bullet whose body has <= 3 lines and contains no nested
                        bullet, the whole body is replaced (reported per body size as bullet-n).

Each modified proof is elaborated (together with the unmodified reference proof, for timing) from
the same prefix state through `ipcheck`.

usage: taileval.py --tree TREE [--inject Iris.AIPM] [--tac iauto] [--ids FILE] [--jobs N]
                   [--out FILE] [--show-fail N] [--limit N]
"""
import argparse, collections, json, os, re, sys
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import iplib

BAD_START = ("·", ".", "case ", "next", "|", "<;>", ")", "]", "}", "⟩", "with", "at ", "using ",
             "termination_by", "decreasing_by", "--", "/-", "<|>", "then", "else")
BAD_END = ("<;>", " by", ":=", " with", "=>", ",", "(", "[", "⟨", "<|", "$", "∘", "from", "·",
           "calc", "first", "do", "<|>", "at", "then", "else", "∧", "→", "+", "-", "*")


def indent_of(line):
    return len(line) - len(line.lstrip(" "))


def simple_line(line):
    s = line.strip()
    return bool(s) and not s.startswith(BAD_START)


def open_brackets(lines):
    """Net bracket balance of a list of lines (cheap guard against cutting inside a term)."""
    txt = re.sub(r"--.*", "", "\n".join(lines))
    return sum(txt.count(a) - txt.count(b) for a, b in ("()", "[]", "{}", "⟨⟩"))


def cuts_for(ref, tac):
    """Return [(kind, new_ref, removed_text)] for a reference proof text."""
    lines = ref.rstrip("\n").split("\n")
    out = []
    if lines[0].strip() != "by" or len(lines) < 2:
        return out
    body = lines[1:]
    if any("\t" in l for l in body):
        return out
    nonempty = [l for l in body if l.strip()]
    if not nonempty:
        return out
    base = indent_of(nonempty[0])
    # --- top-k: last k lines at base indentation
    for k in (1, 2, 3):
        if len(body) <= k:
            break
        tail, head = body[-k:], body[:-k]
        if not all(simple_line(l) and indent_of(l) == base for l in tail):
            break
        prev = next((l for l in reversed(head) if l.strip()), None)
        if prev is None:
            break
        if re.sub(r"--.*", "", prev).rstrip().endswith(BAD_END) or open_brackets(head) != 0:
            continue
        new = "\n".join([lines[0]] + head + [" " * base + tac])
        out.append((f"top-{k}", new, "\n".join(l.strip() for l in tail)))
    # --- bullets with a body of <= 3 lines
    i = 0
    while i < len(body):
        l = body[i]
        s = l.strip()
        if s.startswith("· ") or s == "·":
            bi = indent_of(l)
            j = i + 1
            while j < len(body) and (not body[j].strip() or indent_of(body[j]) > bi):
                j += 1
            first = s[1:].strip()
            blines = ([first] if first else []) + [x.strip() for x in body[i + 1:j] if x.strip()]
            inner_indents = {indent_of(x) for x in body[i + 1:j] if x.strip()}
            nested = any(x.startswith(("·", "case ", "next", "|")) for x in blines[1:]) or \
                (first.startswith(("·", "case ", "next")))
            if 1 <= len(blines) <= 3 and not nested and len(inner_indents) <= 1 and \
                    all(simple_line(x) for x in blines) and open_brackets(blines) == 0 and \
                    blines != [tac]:
                new_body = body[:i] + [" " * bi + "· " + tac] + body[j:]
                out.append((f"bullet-{len(blines)}", "\n".join([lines[0]] + new_body),
                            "\n".join(blines)))
        i += 1
    return out


def norm_msg(m):
    m = m.strip().split("\n")[0]
    m = re.sub(r"\s+", " ", m)
    return m[:90]


_SIMPLE = re.compile(
    r"^(iintro\b.*|iframe\b.*|itrivial|iassumption|isplit|isplitl\b.*|isplitr\b.*|ileft|iright|"
    r"imodintro|inext|iexists\b.*|ipureintro|iexfalso|iempintro|done|rfl|trivial|simp|omega|"
    r"assumption|constructor|iexact\s+\S+|"
    r"(iapply|imod|icases|ihave\s+\S+\s*:=|ispecialize)\s+(?P<h>[^\s()]+)(\s+\$\$.*)?(\s+with\s+.*)?)$")
_HYP = re.compile(r"^(H|IH|h)[\w'₀-₉Φ-ω]*$")


def bookkeeping(removed):
    """Is the removed text pure bookkeeping: only IPM structural tactics that mention no lemma
    (hypothesis names are recognised by the H…/IH…/h… naming convention)?"""
    for line in removed.split("\n"):
        for part in line.split(";"):
            part = part.strip()
            if not part:
                continue
            m = _SIMPLE.match(part)
            if not m:
                return False
            if m.group("h") and not _HYP.match(m.group("h")):
                return False
            if "$$" in part and re.search(r"%\(|\(\w+\.", part):
                return False
    return True


def tail_class(removed):
    """Coarse class of the removed text: which tactic starts its first line."""
    w = removed.split("\n")[0].split()[0] if removed.split() else ""
    return w


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tree", required=True)
    ap.add_argument("--tac", default="iauto", help="the finisher tactic")
    ap.add_argument("--tac-prefix", default="", help="text put in front of the tactic, e.g. "
                    "'set_option iauto.stats true in '; `<tac> stats: …` info messages are recorded")
    ap.add_argument("--inject", default="Iris.AIPM")
    ap.add_argument("--ids")
    ap.add_argument("--jobs", type=int, default=24)
    ap.add_argument("--out")
    ap.add_argument("--timeout", type=int, default=400)
    ap.add_argument("--show-fail", type=int, default=0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--kinds", default="", help="comma separated cut kinds to keep (prefix match)")
    args = ap.parse_args()
    tree = os.path.abspath(args.tree)
    tasks = json.load(open(f"{tree}/tasks.json"))
    if args.ids:
        ids = set(l.strip() for l in open(args.ids) if l.strip())
        tasks = [t for t in tasks if t["id"] in ids]
    tasks = [t for t in tasks if len(t["holes"]) == 1]
    if args.limit:
        tasks = tasks[:args.limit]
    inject = [m for m in args.inject.split(",") if m]
    g = iplib.import_graph(tree)
    blocked = {m: iplib.reachable(g, m) for m in inject}
    kinds = [k for k in args.kinds.split(",") if k]

    def one(t):
        cuts = cuts_for(t["ref"][0], args.tac_prefix + args.tac)
        if kinds:
            cuts = [c for c in cuts if c[0].startswith(tuple(kinds))]
        if not cuts:
            return dict(id=t["id"], cuts=[])
        if any(t["module"] in blocked[m] for m in inject):
            return dict(id=t["id"], cuts=[], blocked=len(cuts))
        src = open(f'{tree}/{t["pkg"]}/{t["file"]}', "rb").read()
        prefix = src[:t["decl_start"]].decode()
        prefix, _ = iplib.inject_import(prefix, inject)
        a, b = t["holes"][0]
        head, rest = src[t["decl_start"]:a].decode(), src[b:t.get("decl_end", b)].decode()
        cands = [head + t["ref"][0] + rest] + [head + c[1] + rest for c in cuts]
        r = iplib.run_ipcheck(tree, t["pkg"], t["file"], t["module"], prefix, cands, states=False,
                              timeout=args.timeout)
        if "error" in r:
            return dict(id=t["id"], cuts=[], err=r["error"], ncuts=len(cuts))
        res = r["results"]
        ref_ok = iplib.result_ok(res[0], t, [t["ref"][0]])
        out = []
        for (kind, new, removed), x in zip(cuts, res[1:]):
            ok = iplib.result_ok(x, t, [new])
            err = next((m["text"] for m in x["msgs"] if m["sev"] == "error"), "")
            stats = [m["text"].strip() for m in x["msgs"] if m["text"].startswith(args.tac + " stats:")]
            out.append(dict(kind=kind, ok=ok, ms=x["ms"], removed=removed, err=err[:1500],
                            bookkeeping=bookkeeping(removed), stats=stats))
        return dict(id=t["id"], ref_ok=ref_ok, ref_ms=res[0]["ms"], cuts=out,
                    prefix_errors=len(r.get("prefixErrors", [])))

    with ThreadPoolExecutor(args.jobs) as ex:
        res = list(ex.map(one, tasks))

    nblocked = sum(r.get("blocked", 0) for r in res)
    nerr = [r for r in res if r.get("err")]
    bad_ref = [r for r in res if r["cuts"] and not r.get("ref_ok")]
    print(f"tasks: {len(tasks)}; with cuts: {sum(1 for r in res if r['cuts'])}; "
          f"cuts skipped because {args.inject} cannot be imported there: {nblocked}; "
          f"infrastructure errors: {len(nerr)}; reference proof not ok: {len(bad_ref)}")
    if nerr:
        print("  e.g.", nerr[0]["id"], nerr[0]["err"][:200])
    rows = collections.defaultdict(list)
    for r in res:
        if not r.get("ref_ok"):
            continue
        for c in r["cuts"]:
            rows[c["kind"]].append((r, c))
            rows["top-all" if c["kind"].startswith("top") else "bullet-all"].append((r, c))
            rows["ALL"].append((r, c))
            if bookkeeping(c["removed"]):
                rows["bookkeeping"].append((r, c))
                rows["bk-" + c["kind"][:3]].append((r, c))
    print(f"{'kind':<11}{'cuts':>6}{'ok':>6}{'rate':>8}{'ms mod(ok)':>12}{'ms ref(ok)':>12}"
          f"{'ms mod(fail)':>14}{'ms ref(fail)':>14}")
    order = ["top-1", "top-2", "top-3", "top-all", "bullet-1", "bullet-2", "bullet-3",
             "bullet-all", "ALL", "bk-top", "bk-bul", "bookkeeping"]
    summary = {}
    print("(bookkeeping = cuts whose removed text consists only of structural IPM tactics that "
          "name no lemma)")
    for kind in order:
        xs = rows.get(kind, [])
        if not xs:
            continue
        ok = [(r, c) for r, c in xs if c["ok"]]
        fl = [(r, c) for r, c in xs if not c["ok"]]
        mean = lambda v: sum(v) / len(v) if v else float("nan")
        row = dict(cuts=len(xs), ok=len(ok), rate=len(ok) / len(xs),
                   ms_mod_ok=mean([c["ms"] for _, c in ok]), ms_ref_ok=mean([r["ref_ms"] for r, _ in ok]),
                   ms_mod_fail=mean([c["ms"] for _, c in fl]),
                   ms_ref_fail=mean([r["ref_ms"] for r, _ in fl]))
        summary[kind] = row
        print(f"{kind:<11}{row['cuts']:>6}{row['ok']:>6}{100*row['rate']:>7.1f}%"
              f"{row['ms_mod_ok']:>12.0f}{row['ms_ref_ok']:>12.0f}"
              f"{row['ms_mod_fail']:>14.0f}{row['ms_ref_fail']:>14.0f}")
    # success rate by the first tactic of the removed text
    by_tac = collections.defaultdict(lambda: [0, 0])
    for r, c in rows.get("ALL", []):
        w = tail_class(c["removed"])
        by_tac[w][0] += 1
        by_tac[w][1] += c["ok"]
    print("\nby first removed tactic (count >= 5):  tactic  ok/cuts")
    for w, (n, k) in sorted(by_tac.items(), key=lambda x: -x[1][0]):
        if n >= 5:
            print(f"  {w:<16}{k:>4}/{n:<4} {100*k/n:5.1f}%")
    msgs = collections.Counter(norm_msg(c["err"]) for _, c in rows.get("ALL", []) if not c["ok"])
    print("\nmost common failure messages:")
    for m, n in msgs.most_common(12):
        print(f"  {n:>4}  {m}")
    slow = sorted(((c["ms"] - r["ref_ms"], r["id"], c["kind"]) for r, c in rows.get("ALL", [])),
                  reverse=True)[:5]
    print("\nlargest slowdowns (ms over reference):", [(int(a), b, k) for a, b, k in slow])
    if args.show_fail:
        n = 0
        for r, c in rows.get("ALL", []):
            if not c["ok"]:
                print("=" * 100)
                print("FAIL", r["id"], c["kind"], f'{c["ms"]}ms')
                print("--- removed:")
                print(c["removed"])
                print("--- error:")
                print(c["err"][:1200])
                n += 1
                if n >= args.show_fail:
                    break
    if args.out:
        json.dump(dict(summary=summary, results=res), open(args.out, "w"), indent=1)


if __name__ == "__main__":
    main()
