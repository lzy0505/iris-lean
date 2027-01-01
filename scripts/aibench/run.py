#!/usr/bin/env python3
"""Run a coding agent (agy or codex) on benchmark tasks and verify the results.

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
import agents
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
    # A hole is the `by sorry` after `... := `.  A proof that starts on the next line drops the blank after
    # `:=`, which is not a change of the statement: the text before a hole may lose its trailing blanks.
    def noby(s):
        t = s.rstrip(b" \t")
        return t if t != s else None
    pre = segs[0]
    if not final.startswith(pre):
        pre = noby(segs[0])
        if pre is None or not final.startswith(pre):
            return False, "prefix changed"
    if not final.endswith(segs[-1]):
        return False, "suffix changed"
    p = len(pre); reps = []
    for s in segs[1:-1]:
        q = final.find(s, p)
        if q < 0 and noby(s) is not None:
            s = noby(s); q = final.find(s, p)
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
    # a hook may pick another template of its arm for this task (`_prompt`)
    prompt = open(f"{armdir}/{fields.pop('_prompt', None) or arm['prompt']}").read().format(**fields)
    open(f"{outdir}/prompt.txt", "w").write(prompt)
    prep = time.time() - tprep
    # stop rule: the session is ended as soon as a verified proof is in the file.  `kill_on_done`: the proof
    # tool reports it (.ip/done);  `stop_on_verified`: the harness watches the file and runs the final check
    # itself on every change (for arms without the tool, so that both get the same stop rule)
    stopv = bool(arm.get("stop_on_verified"))
    kod = bool(arm.get("kill_on_done")) or stopv
    agent = agents.AGENTS[args.agent]
    cmd, on_stdin = agent.command(ws, arm, args)
    if not on_stdin:
        cmd.append(prompt)
    env = dict(os.environ)
    env.update({k: v.replace("{ws}", ws).replace("{tree}", args.tree) for k, v in arm.get("env", {}).items()})
    t0 = time.time()
    timed_out = False
    with open(f"{outdir}/events.jsonl", "w") as ev, open(f"{outdir}/stderr.txt", "w") as er:
        p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=er, text=True, env=env,
                             start_new_session=True, cwd=ws if getattr(agent, "cwd_is_ws", False) else None)

        live = dict(tid=None, started=0)

        def pump():
            for line in p.stdout:
                line = line.rstrip("\n")
                if line.startswith("{"):
                    if live["tid"] is None and '"thread.started"' in line:
                        try:
                            live["tid"] = json.loads(line).get("thread_id")
                        except Exception:
                            pass
                    if '"item.started"' in line and '"command_execution"' in line:
                        live["started"] += 1
                    line = '{"t":%.2f,' % (time.time() - t0) + line[1:]
                ev.write(line + "\n"); ev.flush()
        th = threading.Thread(target=pump, daemon=True); th.start()
        import signal
        killed = False
        verified = threading.Event(); over = threading.Event()

        def watch():
            path = f"{ws}/{relfile(task)}"
            last = open(path, "rb").read()
            while not over.is_set():
                time.sleep(0.1)
                try:
                    cur = open(path, "rb").read()
                except OSError:
                    continue
                if cur == last:
                    continue
                last = cur
                try:
                    ok_now = verify(task, args.tree, ws)[0]
                except Exception:
                    ok_now = False
                if ok_now:
                    try:
                        same = open(path, "rb").read() == cur
                    except OSError:
                        same = False
                    if same:
                        verified.set()
                        return
                    last = None
        if stopv:
            threading.Thread(target=watch, daemon=True).start()
        t_done = None
        try:
            if on_stdin:
                p.stdin.write(prompt)
            p.stdin.close()
            if kod:
                # the proof tool writes .ip/done once a verified proof is in the file: end the session
                while p.poll() is None:
                    if os.path.exists(f"{ws}/.ip/done") or verified.is_set():
                        t_done = time.time() - t0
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
        over.set()
        th.join(timeout=10)
    wall = t_done if (killed and t_done is not None) else time.time() - t0
    if hook and hasattr(hook, "cleanup"):
        hook.cleanup(ws)
    pr = agent.parse(f"{outdir}/events.jsonl", outdir, killed, kod, one_cmd_per_call=bool(arm.get("kill_on_done")))
    usage, turns, ncmd, nmsg, ncalls, n429 = pr["usage"], pr["turns"], pr["ncmd"], pr["nitems"], pr["ncalls"], pr["n429"]
    if pr.get("warn"):
        print(f"[{args.arm}] WARN {tid}: {pr['warn']}", flush=True)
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
    res = dict(id=tid, arm=args.arm, t0_abs=t0, ws=ws, agent=agent.name, model=args.model_used, effort=args.effort_used, ok=ok, prep=prep, check_ms=cms, why=why if not ok else "", proof=why if ok else "",
               wall=wall, imputed_calls=pr.get("imputed", 0), n429=n429, ncalls=ncalls, killed=killed, timed_out=timed_out, infra=(turns == 0 and not timed_out), ncmd=ncmd, nitems=nmsg, ref_lines=task["ref_lines"], **usage)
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
    ap.add_argument("--agent", default=os.environ.get("AIBENCH_AGENT", "codex"), choices=sorted(agents.AGENTS),
                    help="coding agent CLI that does the proofs (default: codex; agy back end is untested)")
    ap.add_argument("--tree", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--work", default=None, help="scratch directory for workspaces (default: <out>/../../work)")
    ap.add_argument("--ids")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--timeout", type=int, default=1800)
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--keep-ws", action="store_true")
    ap.add_argument("--model", help="model for every task (default: the agent CLI's configured model)")
    ap.add_argument("--effort", help="reasoning effort (default: the agent CLI's configured one)")
    args = ap.parse_args()
    if args.work is None:
        args.work = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(args.out))), "work")
    args.tree = os.path.abspath(args.tree)
    os.makedirs(args.out, exist_ok=True)
    snap = snapshot(args.out)
    sys.path.insert(0, snap)
    armdir = f"{snap}/arms/{args.arm}"
    arm = json.load(open(f"{armdir}/arm.json"))
    if args.model:
        arm["model"] = args.model
    if args.effort:
        arm["effort"] = args.effort
    # the model and effort in force are recorded with every result (the CLI's own configuration when not given)
    args.model_used, args.effort_used = agents.AGENTS[args.agent].configured(arm)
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
