"""Coding-agent back ends for run.py: how to start a non-interactive session in a workspace and how to
read token usage / tool calls from its event stream.

A back end provides
  command(ws, arm, args) -> (argv, prompt_on_stdin: bool)      # prompt is appended to argv when not on stdin
  parse(events_file, outdir, killed) -> dict(usage=…, turns=…, ncmd=…, nitems=…, ncalls=…, n429=…)
`usage` always has the keys input_tokens, cached_input_tokens, output_tokens, reasoning_output_tokens
(input includes cached; output includes reasoning), so stats.py is agent-independent.
"""
import glob, json, os

USAGE_KEYS = ("input_tokens", "cached_input_tokens", "output_tokens", "reasoning_output_tokens")


def _events(path):
    for line in open(path):
        try:
            e = json.loads(line)
        except Exception:
            continue
        if isinstance(e, dict):
            yield e


class Codex:
    name = "codex"

    def configured(self, arm):
        """(model, reasoning effort) a session of this arm runs with."""
        cfg = ""
        try:
            cfg = open(os.path.expanduser("~/.codex/config.toml")).read()
        except OSError:
            pass
        import re
        m = re.search(r'^model\s*=\s*"([^"]*)"', cfg, re.M)
        e = re.search(r'^model_reasoning_effort\s*=\s*"([^"]*)"', cfg, re.M)
        return arm.get("model") or (m.group(1) if m else None), arm.get("effort") or (e.group(1) if e else None)

    def live_calls(self, tid):
        """Number of model calls whose usage the session log holds so far (None: log not found)."""
        if not tid:
            return None
        fs = glob.glob(os.path.expanduser(f"~/.codex/sessions/*/*/*/rollout-*{tid}.jsonl"))
        if not fs:
            return None
        try:
            return sum(1 for line in open(fs[0]) if '"token_usage_record"' in line)
        except OSError:
            return None

    def command(self, ws, arm, args):
        # a session that the harness ends keeps its log: the per-call usage is read from it
        kod = bool(arm.get("kill_on_done") or arm.get("stop_on_verified"))
        cmd = ["codex", "exec", "--json"] + ([] if kod else ["--ephemeral"]) + [
            "--skip-git-repo-check", "--no-read-memories",
            "--web-search", "disabled", "-s", "workspace-write", "-c", 'approval_policy="never"', "-C", ws]
        if arm.get("model"):
            cmd += ["-m", arm["model"]]
        if arm.get("effort"):
            cmd += ["--effort", arm["effort"]]
        for c in arm.get("codex_args", []):
            cmd.append(c.replace("{ws}", ws).replace("{tree}", args.tree))
        return cmd + ["-"], True

    def _rollout(self, events_file, outdir):
        """Per-model-call usage records of the session (complete even when the session was killed)."""
        tid = None
        for e in _events(events_file):
            if e.get("type") == "thread.started":
                tid = e.get("thread_id"); break
        if not tid:
            return None
        fs = glob.glob(os.path.expanduser(f"~/.codex/sessions/*/*/*/rollout-*{tid}.jsonl"))
        if not fs:
            return None
        usage = dict.fromkeys(USAGE_KEYS, 0); n = 0; last = None
        with open(f"{outdir}/usage.jsonl", "w") as out:
            for e in _events(fs[0]):
                if e.get("type") != "token_usage_record":
                    continue
                u = e["payload"].get("usage", {})
                for k in usage:
                    usage[k] += u.get(k, 0)
                n += 1; last = u
                out.write(json.dumps(dict(ts=e.get("timestamp"), **u)) + "\n")
        try:
            os.unlink(fs[0])
        except Exception:
            pass
        return usage, n, last

    def parse(self, events_file, outdir, killed, kod, one_cmd_per_call=False):
        usage = dict.fromkeys(USAGE_KEYS, 0); ncmd = nmsg = turns = started = 0
        for e in _events(events_file):
            if e.get("type") == "item.started" and e.get("item", {}).get("type") == "command_execution":
                started += 1
            if e.get("type") == "turn.completed":
                turns += 1
                for k in usage:
                    usage[k] += e.get("usage", {}).get(k, 0)
            if e.get("type") == "item.completed":
                if e.get("item", {}).get("type") == "command_execution":
                    ncmd += 1
                nmsg += 1
        n429 = open(events_file).read().count("429 Too Many")
        ncalls = None; warn = None; imputed = 0
        if kod:
            ru = self._rollout(events_file, outdir)
            if ru is not None and killed and one_cmd_per_call and 0 < ru[1] < started:
                # A killed session can lack the usage record of its last model call (the log is written
                # lazily).  With the proof tool every call runs one command, so the gap is known: count the
                # missing calls like the last recorded one.
                imputed = started - ru[1]
                u = dict(ru[0])
                for k in u:
                    u[k] += imputed * ru[2].get(k, 0)
                ru = (u, started, ru[2])
            if ru is not None:
                if turns and not killed and ru[0]["input_tokens"] != usage["input_tokens"]:
                    warn = f"usage mismatch: rollout {ru[0]} vs events {usage}"
                if killed or not turns:
                    usage = ru[0]
                ncalls = ru[1]
                turns = max(turns, 1 if ru[1] else 0)
        return dict(usage=usage, turns=turns, ncmd=ncmd, nitems=nmsg, ncalls=ncalls, n429=n429, warn=warn, imputed=imputed)


class Agy:
    """Antigravity CLI (`agy`), print mode with NDJSON events.

    NOTE: written from `agy --help` and the JSON result of an unauthenticated run; the event schema of an
    authenticated stream still has to be checked against a real session (see parse)."""
    name = "agy"

    def command(self, ws, arm, args):
        cmd = ["agy", "--print", "--output-format", "stream-json", "--dangerously-skip-permissions",
               "--sandbox", "--no-server", "--disable-slash-commands"]
        if arm.get("agy_model") or arm.get("model"):
            cmd += ["--model", arm.get("agy_model") or arm["model"]]
        if arm.get("effort"):
            cmd += ["--effort", arm["effort"]]
        for c in arm.get("agy_args", []):
            cmd.append(c.replace("{ws}", ws).replace("{tree}", args.tree))
        return cmd, True

    cwd_is_ws = True

    def configured(self, arm):
        return arm.get("agy_model") or arm.get("model"), arm.get("effort")

    def parse(self, events_file, outdir, killed, kod, one_cmd_per_call=False):
        usage = dict.fromkeys(USAGE_KEYS, 0); ncmd = nitems = turns = 0; ncalls = 0
        final = None
        for e in _events(events_file):
            t = e.get("type")
            if isinstance(e.get("usage"), dict) and ("status" in e or t in ("result", "final", "turn_complete")):
                final = e
            if t == "step_update":
                nitems += 1
        if final:
            u = final["usage"]
            cached = u.get("cache_read_tokens", 0); think = u.get("thinking_tokens", 0)
            usage = dict(input_tokens=u.get("input_tokens", 0) + 0, cached_input_tokens=cached,
                         output_tokens=u.get("output_tokens", 0), reasoning_output_tokens=think)
            turns = final.get("num_turns") or 1
        txt = open(events_file).read()
        n429 = txt.count("RESOURCE_EXHAUSTED") + txt.count(" 429")
        return dict(usage=usage, turns=turns, ncmd=ncmd, nitems=nitems, ncalls=ncalls or None, n429=n429, warn=None)


class Sub:
    """A Claude Code subagent as the coding agent.

    The Claude Code binary refuses headless runs that are started from inside an app session, so the model
    cannot be launched as a child process.  Instead run.py starts a waiter (subwait.py) per task, which
    publishes OUT/<task>/ready; the operator session spawns one subagent per ready task (told to read
    OUT/<task>/prompt.txt and work in the workspace) and touches OUT/<task>/subdone when the subagent
    returns.  run.py applies its usual stop rule and final check; subusage.py then takes wall time and token
    usage from the subagent's transcript (calls completed up to the stop time)."""
    name = "sub"

    def command(self, ws, arm, args):
        here = os.path.dirname(os.path.abspath(__file__))
        safe = os.path.basename(ws)
        return ["python3", f"{here}/subwait.py", f"{args.out}/{safe}", ws], True

    def configured(self, arm):
        return arm.get("model") or "claude-sonnet-5-6", arm.get("effort")

    def parse(self, events_file, outdir, killed, kod, one_cmd_per_call=False):
        # placeholder (turns=1 so that the task is not flagged as an infrastructure failure); see subusage.py
        return dict(usage=dict.fromkeys(USAGE_KEYS, 0), turns=1, ncmd=0, nitems=0, ncalls=None, n429=0,
                    warn=None)


AGENTS = {"codex": Codex(), "agy": Agy(), "sub": Sub()}
