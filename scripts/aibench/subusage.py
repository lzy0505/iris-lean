#!/usr/bin/env python3
"""Fill in wall time and token usage of `sub` runs (agents.Sub) from the subagents' transcripts.

  subusage.py TRANSCRIPT_DIR RUN_DIR...

For every task of a run the transcript whose first prompt names the task's output directory is used.
  wall  = stop time (run.py: proof verified / tool reported done / subagent returned) - time of the prompt
  usage = model calls that completed up to the stop time (a call is one message id)
Also lists every tool call that names a path outside the task's workspace (leak check)."""
import glob, json, os, re, sys
from datetime import datetime

KEYS = ("input_tokens", "cached_input_tokens", "output_tokens", "reasoning_output_tokens")


def ts(s):
    return datetime.fromisoformat(s.replace("Z", "+00:00")).timestamp()


def load(path):
    out = []
    for line in open(path):
        try:
            e = json.loads(line)
        except Exception:
            continue
        if isinstance(e, dict):
            out.append(e)
    return out


def first_prompt(es):
    for e in es:
        if e.get("type") == "user":
            c = (e.get("message") or {}).get("content")
            return c if isinstance(c, str) else json.dumps(c)
    return ""


def main():
    main_args(sys.argv[1], sys.argv[2:])


def main_args(tdir, runs):
    trans = {}
    for f in glob.glob(f"{tdir}/agent-*.jsonl"):
        es = load(f)
        fp = first_prompt(es)
        for m in re.findall(r"(/\S+?)/prompt\.txt", fp):
            trans[os.path.abspath(m)] = (f, es)
    for run in runs:
        n = miss = 0
        for rf in sorted(glob.glob(f"{run}/*/result.json")):
            r = json.load(open(rf))
            if r.get("agent") != "sub":
                continue
            n += 1
            od = os.path.abspath(os.path.dirname(rf))
            if od not in trans:
                miss += 1
                r["infra"] = True
                json.dump(r, open(rf, "w"), indent=1)
                continue
            f, es = trans[od]
            stamped = [e for e in es if e.get("timestamp")]
            # the session starts at its prompt (earlier entries are context inherited from the operator)
            t_start = ts(next(e for e in stamped if e.get("type") == "user")["timestamp"])
            if "wall_runner" not in r:
                r["wall_runner"] = r["wall"]
            t_stop = r["t0_abs"] + r["wall_runner"]
            if not r.get("killed") and not r.get("timed_out"):
                # no stop rule fired: the session ends with the subagent's last entry (the operator marks
                # it as returned only later)
                t_stop = min(t_stop, ts(stamped[-1]["timestamp"]))
            calls = {}; model = None; late = 0; tools = []
            for e in stamped:
                if e.get("type") != "assistant":
                    continue
                m = e.get("message") or {}
                if ts(e["timestamp"]) > t_stop + 0.05:
                    late += 1 if m.get("id") not in calls else 0
                    continue
                if m.get("usage"):
                    calls[m["id"]] = m["usage"]; model = m.get("model") or model
                for c in m.get("content") or []:
                    if c.get("type") == "tool_use":
                        tools.append((c.get("name"), json.dumps(c.get("input"))))
            u = dict.fromkeys(KEYS, 0)
            for x in calls.values():
                cr = x.get("cache_read_input_tokens", 0); cw = x.get("cache_creation_input_tokens", 0)
                u["input_tokens"] += x.get("input_tokens", 0) + cr + cw
                u["cached_input_tokens"] += cr
                u["output_tokens"] += x.get("output_tokens", 0)
                u["reasoning_output_tokens"] += (x.get("output_tokens_details") or {}).get("thinking_tokens", 0)
            ws = r.get("ws") or ""
            outside = []
            for name, inp in tools:
                if name == "SubagentHandback":      # how a subagent returns its final line
                    continue
                if name not in ("Bash", "Read", "Edit", "Write", "Grep", "Glob"):
                    outside.append(f"{name}: tool not allowed")
                    continue
                for pth in re.findall(r"/home/[^\s\"'\\;|&)]+", inp):
                    if pth.startswith(ws) or pth == f"{od}/prompt.txt" or "/.elan/" in pth:
                        continue
                    outside.append(f"{name}: {pth}")
            r.update(u)      # stats.py reads the token counts at top level
            r.update(usage=u, wall=max(0.0, t_stop - t_start), ncalls=len(calls), turns=1 if calls else 0,
                     infra=not calls, model=model or r.get("model"), transcript=os.path.basename(f),
                     ncmd=sum(1 for t in tools if t[0] == "Bash"), late_calls=late, outside=outside)
            json.dump(r, open(rf, "w"), indent=1)
            if outside:
                print(f"OUTSIDE {r['id']}: {outside[:4]}")
        print(f"{run}: {n} sub results, {miss} without transcript")


if __name__ == "__main__":
    main()
