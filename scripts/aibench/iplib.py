"""Shared helpers for the ip tool / offline evaluation."""
import json, os, re, subprocess, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
IPCHECK = os.environ.get("IPCHECK", f"{HERE}/iptool/.lake/build/bin/ipcheck")
PKGS = ("Iris", "IrisITree")


def lean_path(tree):
    ps = [f"{tree}/Iris/.lake/build/lib/lean", f"{tree}/Iris/.lake/packages/Qq/.lake/build/lib/lean",
          f"{tree}/Iris/.lake/packages/batteries/.lake/build/lib/lean",
          f"{tree}/IrisITree/.lake/build/lib/lean",
          f"{tree}/IrisITree/.lake/packages/Coinductive/.lake/build/lib/lean"]
    for extra in ("Bubble", "AiPM"):
        if os.path.isdir(f"{tree}/{extra}/.lake/build/lib/lean"):
            ps.append(f"{tree}/{extra}/.lake/build/lib/lean")
    return ":".join(ps)


_import_re = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.M)


def import_graph(tree):
    g = {}
    for pkg in PKGS + tuple(x for x in ("Bubble", "AiPM") if os.path.isdir(f"{tree}/{x}")):
        root = f"{tree}/{pkg}"
        for dp, dn, fn in os.walk(root):
            if ".lake" in dp:
                dn[:] = []
                continue
            for f in fn:
                if f.endswith(".lean"):
                    p = os.path.join(dp, f)
                    mod = os.path.relpath(p, root)[:-5].replace("/", ".")
                    try:
                        head = open(p, encoding="utf-8").read(20000)
                    except Exception:
                        continue
                    g[mod] = set(_import_re.findall(head))
    return g


def reachable(g, start):
    seen, todo = set(), [start]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        todo.extend(g.get(m, ()))
    return seen


def inject_import(prefix, mods):
    """Insert `public import M` lines after the last import line of the header."""
    last = None
    for m in _import_re.finditer(prefix[:20000]):
        last = m
    if last is None:
        return prefix, 0
    eol = prefix.find("\n", last.end())
    ins = "".join(f"public import {m}\n" for m in mods)
    return prefix[:eol + 1] + ins + prefix[eol + 1:], len(mods)


def hole_indent(src, a):
    ls = src.rfind(b"\n", 0, a) + 1
    line = src[ls:a]
    return " " * (len(line) - len(line.lstrip(b" ")) + 2)


def by_block(script, indent="  "):
    """Turn a tactic script (lines at column 0) into a `by` block."""
    lines = script.strip("\n").split("\n")
    return "by\n" + "\n".join((indent + l) if l.strip() else l for l in lines)


def fill(src, task, scripts):
    """Return [(a, b, replacement_text)] for each hole; scripts: tactic scripts, one per hole (the
    last is reused if there are fewer scripts than holes)."""
    out = []
    for i, (a, b) in enumerate(task["holes"]):
        s = scripts[i] if i < len(scripts) else scripts[-1]
        out.append((a, b, by_block(s, hole_indent(src, a))))
    return out


def build_candidate(src, task, scripts):
    """Text of the declaration (decl_start .. end of last hole) with holes filled by scripts."""
    out, pos = [], task["decl_start"]
    for a, b, rep in fill(src, task, scripts):
        out.append(src[pos:a].decode()); out.append(rep); pos = b
    out.append(src[pos:task.get("decl_end", pos)].decode())
    return "".join(out)


_BANNED = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")


def result_ok(res, task, scripts):
    """Is an ipcheck candidate result a complete proof? `scripts`: the proof texts used."""
    if res.get("ok"):
        ok = True
    else:
        errs = [m for m in res["msgs"] if m["sev"] == "error"]
        ok = (not errs) and bool(task.get("allow_sorry_warn"))
    if not ok:
        return False
    return not any(_BANNED.search(re.sub(r"--.*", "", s)) for s in scripts)


def apply_fill(src, task, scripts):
    out, pos = [], 0
    for a, b, rep in fill(src, task, scripts):
        out.append(src[pos:a]); out.append(rep.encode()); pos = b
    out.append(src[pos:])
    return b"".join(out)


def run_ipcheck(tree, pkg, file, module, prefix, candidates, states=True, timeout=300):
    req = dict(file=file, module=module, prefix=prefix, candidates=candidates, states=states)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(req, f)
        rf = f.name
    env = dict(os.environ, LEAN_PATH=lean_path(tree))
    try:
        r = subprocess.run([IPCHECK, rf], cwd=f"{tree}/{pkg}", env=env, capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(error="timeout")
    finally:
        os.unlink(rf)
    try:
        return json.loads(r.stdout.strip().splitlines()[-1])
    except Exception:
        return dict(error=f"ipcheck failed (exit {r.returncode}): {r.stderr[-500:]} {r.stdout[-300:]}")


IPX = os.environ.get("IPX", f"{HERE}/ipx/.lake/build/bin/ipx")
CLOSERS0 = ["iassumption", "itrivial", "iframe", "rfl", "trivial", "iframe; itrivial", "imodintro; iframe",
            "simp", "omega"]
CLOSERS = CLOSERS0 + ["iauto"]
# `ibubble` (https://github.com/ISTA-PLV/bubble) is a general finishing tactic for Iris Lean; with `?` it
# reports the proof script it found, which the engine writes into the proof instead of the call, so the
# final proof neither imports Bubble nor reruns the search.
BUBBLE = ["ibubble? pureBy (first | assumption | simp_all | omega)"]
if os.environ.get("IPX_BUBBLE") == "both":
    BUBBLE = ["ibubble?"] + BUBBLE


def default_closers(tree):
    """finishers available in this tree"""
    if os.path.isdir(f"{tree}/Bubble/.lake/build/lib/lean"):
        return CLOSERS0 + BUBBLE
    if os.path.exists(f"{tree}/Iris/Iris/AIPM/Auto.lean"):
        return CLOSERS
    return CLOSERS0


_GRAPH = {}


def task_prefix(tree, task, src):
    """source before the declaration, with the finisher's import added where the module order allows it"""
    if tree not in _GRAPH:
        _GRAPH[tree] = import_graph(tree)
    inj = [m for m in default_inject(tree) if task["module"] not in reachable(_GRAPH[tree], m)]
    return inject_import(src[:task["decl_start"]].decode(), inj)[0]


SEARCH_HB = int(os.environ.get("IPX_SEARCH_HB", "4000"))


# flow notation (`use`/`get` steps, tool-kept flat context): default for callers that do not say
FLOW = bool(os.environ.get("IPX_FLOW"))
# hints on a failing apply step: "s" = lemmas whose conclusion fits the goal, "e" = where lemma and goal differ
HINTS = os.environ.get("IPX_HINTS", "")


def default_inject(tree, flow=None):
    inj = ["Bubble"] if os.path.isdir(f"{tree}/Bubble/.lake/build/lib/lean") else []
    if (FLOW if flow is None else flow) and os.path.isdir(f"{tree}/AiPM/.lake/build/lib/lean"):
        inj.append("AiPM")
    return inj
PREPS = ["imodintro", "iintro *"] + [p for p in os.environ.get("IPX_PREPS_EXTRA", "").split(";") if p]
ALTS = {
    "iexact": ["iapply{rest}", "iframe{rest}", "iassumption"],
    "imod": ["icases{rest}"],
    "done": ["itrivial", "iframe"],
}
if os.environ.get("IPX_WP_ALTS"):
    ALTS["iapply"] = ["wp_apply{rest}"]


def run_ipx(tree, task, prefix, decl, holes, candidates, repair=True, aliases=None, timeout=300,
            closers=None, preps=None, alts=None, max_repairs=8, flow=None, hints=None):
    """candidates: list of lists of scripts (one per hole). holes: byte ranges relative to decl."""
    flow = FLOW if flow is None else flow
    req = dict(file=task["file"], module=task["module"], prefix=prefix, decl=decl, holes=holes,
               candidates=candidates, repair=repair, closers=default_closers(tree) if closers is None else closers,
               preps=PREPS if preps is None else preps, alts=ALTS if alts is None else alts,
               aliases=aliases or {}, maxRepairs=max_repairs,
               allowSorry=bool(task.get("allow_sorry_warn")), searchHb=SEARCH_HB, flow=bool(flow),
               hints=HINTS if hints is None else hints)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(req, f)
        rf = f.name
    env = dict(os.environ, LEAN_PATH=lean_path(tree))
    try:
        r = subprocess.run([IPX, rf], cwd=f'{tree}/{task["pkg"]}', env=env, capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        return dict(error="timeout")
    finally:
        os.unlink(rf)
    try:
        return json.loads(r.stdout.strip().splitlines()[-1])
    except Exception:
        return dict(error=f"ipx failed (exit {r.returncode}): {r.stderr[-800:]} {r.stdout[-300:]}")


def decl_and_holes(src, task):
    """(decl text, holes relative to decl in bytes)"""
    a0 = task["decl_start"]
    decl = src[a0:task["decl_end"]].decode()
    return decl, [[a - a0, b - a0] for a, b in task["holes"]]


def _pdeathsig():
    try:
        import ctypes, signal
        ctypes.CDLL("libc.so.6").prctl(1, signal.SIGKILL)
    except Exception:
        pass


def start_daemon(tree, task, prefix, decl, holes, d, repair=True, closers=None, preps=None, alts=None,
                 aliases=None, max_repairs=8, wait=120, block=True, flow=None, hints=None):
    """Start an ipx daemon serving requests for this task via the fifo d/req.fifo; returns (Popen, header)."""
    os.makedirs(d, exist_ok=True)
    fifo = f"{d}/req.fifo"
    if not os.path.exists(fifo):
        os.mkfifo(fifo)
    req = dict(file=task["file"], module=task["module"], prefix=prefix, decl=decl, holes=holes, candidates=[],
               repair=repair, closers=default_closers(tree) if closers is None else closers,
               preps=PREPS if preps is None else preps, alts=ALTS if alts is None else alts,
               aliases=aliases or {}, maxRepairs=max_repairs, allowSorry=bool(task.get("allow_sorry_warn")), searchHb=SEARCH_HB,
               serve=d, flow=bool(FLOW if flow is None else flow), hints=HINTS if hints is None else hints)
    json.dump(req, open(f"{d}/daemon_req.json", "w"))
    env = dict(os.environ, LEAN_PATH=lean_path(tree))
    p = subprocess.Popen([IPX, f"{d}/daemon_req.json"], cwd=f'{tree}/{task["pkg"]}', env=env,
                         stdout=subprocess.DEVNULL, stderr=open(f"{d}/daemon.err", "w"), preexec_fn=_pdeathsig)
    import time
    open(f"{d}/starting", "w").write(str(p.pid))
    if not block:
        return p, None
    t0 = time.time()
    while not os.path.exists(f"{d}/ready"):
        if p.poll() is not None or time.time() - t0 > wait:
            return p, None
        time.sleep(0.01)
    try:
        return p, json.load(open(f"{d}/ready"))
    except Exception:
        return p, None


def daemon_call(d, candidates, timeout=240, **opts):
    """Send candidates to the daemon of directory d; None if no daemon is listening."""
    import time
    fifo = f"{d}/req.fifo"
    if not os.path.exists(fifo):
        return None
    if not os.path.exists(f"{d}/ready") and os.path.exists(f"{d}/starting"):
        # started without waiting: give it time to elaborate the file prefix
        try:
            pid = int(open(f"{d}/starting").read())
        except Exception:
            pid = None
        t0 = time.time()
        while not os.path.exists(f"{d}/ready") and time.time() - t0 < 120:
            if pid and not os.path.exists(f"/proc/{pid}"):
                return None
            time.sleep(0.01)
    rid = f"{d}/q{os.getpid()}_{time.time_ns()}.json"
    json.dump(dict(candidates=candidates, **opts), open(rid, "w"))
    try:
        fd = os.open(fifo, os.O_WRONLY | os.O_NONBLOCK)
    except OSError:
        return None
    try:
        os.write(fd, (rid + "\n").encode())
    finally:
        os.close(fd)
    t0 = time.time()
    while not os.path.exists(rid + ".res"):
        if time.time() - t0 > timeout:
            return dict(error="timeout")
        time.sleep(0.005)
    try:
        r = json.load(open(rid + ".res"))
    except Exception as ex:
        r = dict(error=f"bad daemon answer {ex!r}")
    for f in (rid, rid + ".res"):
        try:
            os.unlink(f)
        except Exception:
            pass
    return r
