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

    def command(self, ws, arm, args):
        kod = bool(arm.get("kill_on_done"))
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
        usage = dict.fromkeys(USAGE_KEYS, 0); n = 0
        with open(f"{outdir}/usage.jsonl", "w") as out:
            for e in _events(fs[0]):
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

    def parse(self, events_file, outdir, killed, kod):
        usage = dict.fromkeys(USAGE_KEYS, 0); ncmd = nmsg = turns = 0
        for e in _events(events_file):
            if e.get("type") == "turn.completed":
                turns += 1
                for k in usage:
                    usage[k] += e.get("usage", {}).get(k, 0)
            if e.get("type") == "item.completed":
                if e.get("item", {}).get("type") == "command_execution":
                    ncmd += 1
                nmsg += 1
        n429 = open(events_file).read().count("429 Too Many")
        ncalls = None; warn = None
        if kod:
            ru = self._rollout(events_file, outdir)
            if ru is not None:
                if turns and not killed and ru[0]["input_tokens"] != usage["input_tokens"]:
                    warn = f"usage mismatch: rollout {ru[0]} vs events {usage}"
                if killed or not turns:
                    usage = ru[0]
                ncalls = ru[1]
                turns = max(turns, 1 if ru[1] else 0)
        return dict(usage=usage, turns=turns, ncmd=ncmd, nitems=nmsg, ncalls=ncalls, n429=n429, warn=warn)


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

    def parse(self, events_file, outdir, killed, kod):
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


AGENTS = {"codex": Codex(), "agy": Agy()}
