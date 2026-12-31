#!/usr/bin/env python3
"""Create a benchmark tree: a copy of the repo sources where every `by` block that uses an Iris
proof mode tactic is replaced by `by sorry`, plus tasks.json describing every hole.

usage: mkbench.py <repo> <extract_dir_Iris> <extract_dir_IrisITree> <dest> [--import-ai]
"""
import json, glob, os, sys, shutil, re

HOLE = b"by sorry"


def is_ipm(k):
    return k.startswith("Iris.ProofMode.") or k in ("Iris.tacticIaaccintro___", "Iris.tacticIauintro")


def main():
    repo, ex_iris, ex_itree, dest = sys.argv[1:5]
    os.makedirs(dest, exist_ok=True)
    for pkg in ("Iris", "IrisITree"):
        for sub in os.listdir(os.path.join(repo, pkg)):
            if sub == ".lake":
                continue
            s, d = os.path.join(repo, pkg, sub), os.path.join(dest, pkg, sub)
            if os.path.isdir(s):
                shutil.copytree(s, d, dirs_exist_ok=True)
            else:
                os.makedirs(os.path.dirname(d), exist_ok=True)
                shutil.copy2(s, d)
    shutil.copytree(os.path.join(repo, "docs"), os.path.join(dest, "docs"), dirs_exist_ok=True)
    tasks = []
    for pkg, ex in (("Iris", ex_iris), ("IrisITree", ex_itree)):
        byfile = {}
        for f in sorted(glob.glob(os.path.join(ex, "*.jsonl"))):
            for l in open(f):
                d = json.loads(l)
                hs = [h for h in d["holes"] if any(is_ipm(k) for k in h["kinds"])]
                if hs:
                    d["holes"] = hs
                    byfile.setdefault(d["file"], []).append(d)
        for file, decls in sorted(byfile.items()):
            src = open(os.path.join(repo, pkg, file), "rb").read()
            decls.sort(key=lambda d: d["start"])
            out = bytearray()
            pos = 0
            for d in decls:
                newholes = []
                refs = []
                for h in sorted(d["holes"], key=lambda h: h["start"]):
                    out += src[pos:h["start"]]
                    newholes.append([len(out), len(out) + len(HOLE)])
                    out += HOLE
                    refs.append(src[h["start"]:h["stop"]].decode())
                    pos = h["stop"]
                kinds = sorted({k for h in d["holes"] for k in h["kinds"] if is_ipm(k)})
                tasks.append(dict(
                    pkg=pkg, file=file, module=d["module"], name=d["name"], kind=d["kind"],
                    holes=newholes, ref=refs, ref_lines=sum(r.count("\n") + 1 for r in refs),
                    ref_chars=sum(len(r) for r in refs), kinds=kinds,
                    orig_start=d["start"], orig_stop=d["stop"]))
            out += src[pos:]
            out = bytes(out)
            # compute line numbers (1-based) of decl start in new file
            ti = [t for t in tasks if t["pkg"] == pkg and t["file"] == file]
            # decl start offset in new file: shift by cumulative delta of earlier holes
            delta = 0
            allholes = sorted(((h["start"], h["stop"]) for d in decls for h in d["holes"]))
            for t in ti:
                shift = sum(len(HOLE) - (b - a) for a, b in allholes if b <= t["orig_start"])
                ns = t["orig_start"] + shift
                t["decl_start"] = ns
                t["decl_end"] = t["orig_stop"] + sum(len(HOLE) - (b - a) for a, b in allholes if b <= t["orig_stop"])
                t["line"] = out.count(b"\n", 0, ns) + 1
                t["hole_lines"] = [out.count(b"\n", 0, h[0]) + 1 for h in t["holes"]]
                t["id"] = f'{t["module"]}:{t["name"] or "anon"}:{t["line"]}'
                del t["orig_start"], t["orig_stop"]
            open(os.path.join(dest, pkg, file), "wb").write(out)
    json.dump(tasks, open(os.path.join(dest, "tasks.json"), "w"), indent=1)
    print(len(tasks), "tasks")


if __name__ == "__main__":
    main()
