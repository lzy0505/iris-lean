#!/usr/bin/env python3
"""Run codex on benchmark tasks and verify the results.

usage: run.py --arm ARM --tree TREE --out OUTDIR [--ids FILE | --all] [--jobs N] [--timeout S]

An arm is described by arms/<ARM>.json (next to this script):
  {"prompt": "<template file>", "copy": ["relative files/dirs copied from arms/<ARM>/ into workspace"],
   "effort": null, "model": null}
Template placeholders: {file} {name} {line} {decl} {check} and arm-specific ones filled by an
optional hook script arms/<ARM>/hook.py (function extra(task, ws, tree) -> dict).
"""
import argparse, json, os, shutil, subprocess, sys, time, re, importlib.util, threading
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
LEAN = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean")
BANNED = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")


def lean_path(tree):
    ps = [f"{tree}/Iris/.lake/build/lib/lean", f"{tree}/Iris/.lake/packages/Qq/.lake/build/lib/lean",
          f"{tree}/Iris/.lake/packages/batteries/.lake/build/lib/lean",
          f"{tree}/IrisITree/.lake/build/lib/lean",
          f"{tree}/IrisITree/.lake/packages/Coinductive/.lake/build/lib/lean"]
    return ":".join(ps)


def make_ws(task, tree, ws, arm, armdir):
    if os.path.exists(ws):
        shutil.rmtree(ws)
    os.makedirs(ws)
    if arm.get("minimal_ws"):
        # the proof tool needs only the file that holds the theorem
        os.makedirs(os.path.dirname(f"{ws}/{relfile(task)}"), exist_ok=True)
        shutil.copy2(f"{tree}/{relfile(task)}", f"{ws}/{relfile(task)}")
    else:
        for pkg in ("Iris", "IrisITree"):
            shutil.copytree(f"{tree}/{pkg}", f"{ws}/{pkg}", ignore=shutil.ignore_patterns(".lake"))
        shutil.copytree(f"{tree}/docs", f"{ws}/docs")
    with open(f"{ws}/lean-check", "w") as f:
        f.write(f"""#!/bin/sh
# usage: ./lean-check <file.lean>   -- elaborate one file and print Lean's messages
LEAN_PATH={lean_path(tree)} exec {LEAN} "$@"
""")
    os.chmod(f"{ws}/lean-check", 0o755)
    for c in arm.get("copy", []):
        s, d = f"{armdir}/{c}", f"{ws}/{c}"
        if os.path.isdir(s):
            shutil.copytree(s, d, dirs_exist_ok=True)
        else:
            shutil.copy2(s, d)


def relfile(task):
    return f'{task["pkg"]}/{task["file"]}'


def verify(task, tree, ws):
    """Return (ok, reason)."""
    orig = open(f"{tree}/{relfile(task)}", "rb").read()
    final = open(f"{ws}/{relfile(task)}", "rb").read()
    segs, pos = [], 0
    for a, b in task["holes"]:
        segs.append(orig[pos:a]); pos = b
    segs.append(orig[pos:])
    if not final.startswith(segs[0]):
        return False, "prefix changed"
    if not final.endswith(segs[-1]):
        return False, "suffix changed"
    p = len(segs[0]); reps = []
    for s in segs[1:-1]:
        q = final.find(s, p)
        if q < 0:
            return False, "middle segment changed"
        reps.append(final[p:q]); p = q + len(s)
    end = len(final) - len(segs[-1])
    if end < p:
        return False, "overlap"
    reps.append(final[p:end])
    for r in reps:
        txt = re.sub(r"--.*", "", r.decode(errors="replace"))
        if BANNED.search(txt):
            return False, "banned token in proof"
    # other files unchanged
    l0 = final.count(b"\n", 0, task["decl_start"]) + 1
    l1 = final.count(b"\n", 0, end) + 1
    env = dict(os.environ, LEAN_PATH=lean_path(tree))
    try:
        r = subprocess.run([LEAN, "--json", relfile(task)], cwd=ws, env=env, capture_output=True,
                           text=True, timeout=900)
    except subprocess.TimeoutExpired:
        return False, "lean timeout"
    errs = []
    for line in r.stdout.splitlines():
        try:
            m = json.loads(line)
        except Exception:
            continue
        ln = m.get("pos", {}).get("line", 0)
        if m.get("severity") == "error":
            errs.append(f'{ln}: {m.get("data", "")[:200]}')
        elif "sorry" in m.get("data", "") and l0 <= ln <= l1 and not task.get("allow_sorry_warn"):
            errs.append(f"{ln}: uses sorry")
    if errs:
        return False, "lean: " + " | ".join(errs[:3])
    if r.returncode != 0:
        return False, f"lean exit {r.returncode}: {r.stderr[:200]}"
    return True, b"\n".join(reps).decode(errors="replace")


def check_ms(task, tree, final):
    """Elaboration time (ms) of the final declaration, measured with ipcheck (best of 2)."""
    import iplib
    orig = open(f"{tree}/{relfile(task)}", "rb").read()
    suffix = orig[task["holes"][-1][1]:]
    end = len(final) - len(suffix)
    prefix = final[:task["decl_start"]].decode()
    decl = final[task["decl_start"]:end].decode()
    best = None
    for _ in range(2):
        r = iplib.run_ipcheck(tree, task["pkg"], task["file"], task["module"], prefix, [decl], states=False)
        try:
            ms = r["results"][0]["ms"]
        except Exception:
            return None
        best = ms if best is None else min(best, ms)
    return best


def decl_text(task, tree):
    src = open(f"{tree}/{relfile(task)}", "rb").read()
    end = task["holes"][-1][1]
    return src[task["decl_start"]:end].decode()


def rollout_usage(events_file, outdir):
    """Sum per-call token usage records of the codex session; returns (usage, ncalls) or None."""
    import glob
    tid = None
    for line in open(events_file):
        if '"thread.started"' in line:
            try:
                tid = json.loads(line)["thread_id"]
            except Exception:
                pass
            break
    if not tid:
        return None
    fs = glob.glob(os.path.expanduser(f"~/.codex/sessions/*/*/*/rollout-*{tid}.jsonl"))
    if not fs:
        return None
    usage = dict(input_tokens=0, cached_input_tokens=0, output_tokens=0, reasoning_output_tokens=0)
    n = 0
    with open(f"{outdir}/usage.jsonl", "w") as out:
        for line in open(fs[0]):
            if '"token_usage_record"' not in line:
                continue
            try:
                e = json.loads(line)
            except Exception:
                continue
            if e.get("type") != "token_usage_record":
                continue
            u = e["payload"].get("usage", {})
            for k in usage:
                usage[k] += u.get(k, 0)
            n += 1
            out.write(json.dumps(dict(ts=e.get("timestamp"), **u)) + "\n")
    try:
        os.unlink(fs[0])
    except Exception:
        pass
    return usage, n


def run_task(task, args, arm, armdir, hook):
    tid = task["id"]
    safe = re.sub(r"[^A-Za-z0-9_.-]", "_", tid)
    outdir = f"{args.out}/{safe}"
    resf = f"{outdir}/result.json"
    if os.path.exists(resf) and not args.force:
        r = json.load(open(resf))
        if not r.get("infra"):
            return r
    os.makedirs(outdir, exist_ok=True)
    ws = f"{args.work}/{args.arm}/{safe}"
    tprep = time.time()
    make_ws(task, args.tree, ws, arm, armdir)
    fields = dict(file=relfile(task), name=task["name"] or "(anonymous)", line=task["line"],
                  hole_line=task["hole_lines"][0], decl=decl_text(task, args.tree), check="./lean-check",
                  nholes=len(task["holes"]))
    if hook:
        fields.update(hook.extra(task, ws, args.tree, fields))
    prompt = open(f"{armdir}/{arm['prompt']}").read().format(**fields)
    open(f"{outdir}/prompt.txt", "w").write(prompt)
    prep = time.time() - tprep
    kod = bool(arm.get("kill_on_done"))
    cmd = ["codex", "exec", "--json"] + ([] if kod else ["--ephemeral"]) + [
           "--skip-git-repo-check", "--no-read-memories",
           "--web-search", "disabled", "-s", "workspace-write", "-c", 'approval_policy="never"',
           "-C", ws]
    if arm.get("model"):
        cmd += ["-m", arm["model"]]
    if arm.get("effort"):
        cmd += ["--effort", arm["effort"]]
    for c in arm.get("codex_args", []):
        cmd.append(c.replace("{ws}", ws).replace("{tree}", args.tree))
    cmd.append("-")
    env = dict(os.environ)
    env.update({k: v.replace("{ws}", ws).replace("{tree}", args.tree) for k, v in arm.get("env", {}).items()})
    t0 = time.time()
    timed_out = False
    with open(f"{outdir}/events.jsonl", "w") as ev, open(f"{outdir}/stderr.txt", "w") as er:
        p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=er, text=True, env=env,
                             start_new_session=True)

        def pump():
            for line in p.stdout:
                line = line.rstrip("\n")
                if line.startswith("{"):
                    line = '{"t":%.2f,' % (time.time() - t0) + line[1:]
                ev.write(line + "\n"); ev.flush()
        th = threading.Thread(target=pump, daemon=True); th.start()
        import signal
        killed = False
        try:
            p.stdin.write(prompt); p.stdin.close()
            if kod:
                # the proof tool writes .ip/done once a verified proof is in the file: end the session
                while p.poll() is None:
                    if os.path.exists(f"{ws}/.ip/done"):
                        killed = True
                        try:
                            os.killpg(p.pid, signal.SIGKILL)
                        except Exception:
                            pass
                        p.wait()
                        break
                    if time.time() - t0 > args.timeout:
                        raise subprocess.TimeoutExpired(cmd, args.timeout)
                    time.sleep(0.03)
            else:
                p.wait(timeout=args.timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except Exception:
                pass
            p.wait()
        th.join(timeout=10)
    wall = time.time() - t0
    if hook and hasattr(hook, "cleanup"):
        hook.cleanup(ws)
    usage = dict(input_tokens=0, cached_input_tokens=0, output_tokens=0, reasoning_output_tokens=0)
    ncmd = 0; nmsg = 0; turns = 0
    for line in open(f"{outdir}/events.jsonl"):
        try:
            e = json.loads(line)
        except Exception:
            continue
        if e.get("type") == "turn.completed":
            turns += 1
            for k in usage:
                usage[k] += e.get("usage", {}).get(k, 0)
        if e.get("type") == "item.completed":
            it = e.get("item", {})
            if it.get("type") == "command_execution":
                ncmd += 1
            nmsg += 1
    n429 = open(f"{outdir}/events.jsonl").read().count("429 Too Many")
    ncalls = None
    if kod:
        # per-model-call usage from the session rollout (complete even when the session was ended early)
        ru = rollout_usage(f"{outdir}/events.jsonl", outdir)
        if ru is not None:
            if turns and not killed and ru[0]["input_tokens"] != usage["input_tokens"]:
                print(f"[{args.arm}] WARN usage mismatch {tid}: rollout {ru[0]} vs events {usage}", flush=True)
            if killed or not turns:
                usage = ru[0]
            ncalls = ru[1]
            turns = max(turns, 1 if ru[1] else 0)
    try:
        ok, why = verify(task, args.tree, ws)
    except Exception as ex:
        ok, why = False, f"verify exception {ex!r}"
    cms = None
    try:
        shutil.copy2(f"{ws}/{relfile(task)}", f"{outdir}/final.lean")
        if os.path.exists(f"{ws}/.ip/log.jsonl"):
            shutil.copy2(f"{ws}/.ip/log.jsonl", f"{outdir}/iplog.jsonl")
        if ok:
            cms = check_ms(task, args.tree, open(f"{outdir}/final.lean", "rb").read())
    except Exception:
        pass
    res = dict(id=tid, arm=args.arm, ok=ok, prep=prep, check_ms=cms, why=why if not ok else "", proof=why if ok else "",
               wall=wall, n429=n429, ncalls=ncalls, killed=killed, timed_out=timed_out, infra=(turns == 0 and not timed_out), ncmd=ncmd, nitems=nmsg, ref_lines=task["ref_lines"], **usage)
    json.dump(res, open(resf, "w"), indent=1)
    if not args.keep_ws:
        shutil.rmtree(ws, ignore_errors=True)
    print(f'[{args.arm}] {"OK " if ok else "FAIL"} {tid} wall={wall:.0f}s in={usage["input_tokens"]} '
          f'cached={usage["cached_input_tokens"]} out={usage["output_tokens"]} cmds={ncmd} {"" if ok else why[:120]}',
          flush=True)
    return res


def snapshot(out):
    """Freeze the harness (scripts, arms, engine binaries) used by this run in OUT/_snap, so that later
    edits or rebuilds cannot affect a run in progress; a resumed run reuses its snapshot."""
    snap = f"{os.path.abspath(out)}/_snap"
    if os.path.exists(f"{snap}/.complete"):
        return snap
    shutil.rmtree(snap, ignore_errors=True)
    os.makedirs(snap)
    for f in os.listdir(HERE):
        if f.endswith(".py"):
            shutil.copy2(f"{HERE}/{f}", f"{snap}/{f}")
    shutil.copytree(f"{HERE}/arms", f"{snap}/arms")
    for proj, exes in (("ipx", ["ipx"]), ("iptool", ["ipcheck", "ipctx"])):
        os.makedirs(f"{snap}/{proj}/.lake/build/bin", exist_ok=True)
        for exe in exes:
            src = f"{HERE}/{proj}/.lake/build/bin/{exe}"
            if os.path.exists(src):
                shutil.copy2(src, f"{snap}/{proj}/.lake/build/bin/{exe}")
    open(f"{snap}/.complete", "w").write("ok")
    return snap


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--arm", required=True)
    ap.add_argument("--tree", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--work", default=None, help="scratch directory for workspaces (default: <out>/../../work)")
    ap.add_argument("--ids")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=1800)
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--keep-ws", action="store_true")
    args = ap.parse_args()
    if args.work is None:
        args.work = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(args.out))), "work")
    args.tree = os.path.abspath(args.tree)
    os.makedirs(args.out, exist_ok=True)
    snap = snapshot(args.out)
    sys.path.insert(0, snap)
    armdir = f"{snap}/arms/{args.arm}"
    arm = json.load(open(f"{armdir}/arm.json"))
    hook = None
    if os.path.exists(f"{armdir}/hook.py"):
        spec = importlib.util.spec_from_file_location("hook", f"{armdir}/hook.py")
        hook = importlib.util.module_from_spec(spec); spec.loader.exec_module(hook)
    tasks = json.load(open(f"{args.tree}/tasks.json"))
    if not args.all:
        ids = [l.strip() for l in open(args.ids) if l.strip()]
        byid = {t["id"]: t for t in tasks}
        tasks = [byid[i] for i in ids]
    os.makedirs(args.out, exist_ok=True)
    with ThreadPoolExecutor(args.jobs) as ex:
        res = list(ex.map(lambda t: run_task(t, args, arm, armdir, hook), tasks))
    n = len(res); ok = sum(r["ok"] for r in res)
    print(f"solved {ok}/{n}")


if __name__ == "__main__":
    main()
