#!/usr/bin/env python3
"""Summarise result dirs. usage: stats.py DIR [DIR2 ...] [--ids FILE] [--common] [--no429]

wall = harness preparation + codex session + elaboration time of the final proof.
cost = (input - cached) + 0.1*cached + 8*output   (token cost units)
"""
import json, glob, sys, os


def cost(r):
    return (r['input_tokens'] - r['cached_input_tokens']) + 0.1 * r['cached_input_tokens'] + 8 * r['output_tokens']


def wall(r):
    return r['wall'] + (r.get('prep') or 0) + (r.get('check_ms') or 0) / 1000


def n429(r, d):
    if r.get('n429') is not None:
        return r['n429']
    safe = ''.join(c if (c.isalnum() or c in '_.-') else '_' for c in r['id'])
    try:
        return open(f'{d}/{safe}/events.jsonl').read().count('429 Too Many')
    except Exception:
        return 0


def load(d):
    out = {}
    for f in glob.glob(f'{d}/*/result.json'):
        r = json.load(open(f))
        if r.get('infra'):
            continue
        r['_n429'] = n429(r, d)
        out[r['id']] = r
    return out


def summ(name, rs):
    n = len(rs)
    if n == 0:
        print(name, 'empty'); return
    ok = sum(r['ok'] for r in rs)
    tin = sum(r['input_tokens'] for r in rs); tc = sum(r['cached_input_tokens'] for r in rs)
    to = sum(r['output_tokens'] for r in rs)
    c = sum(cost(r) for r in rs); w = sum(wall(r) for r in rs)
    walls = sorted(wall(r) for r in rs)
    calls = [r['ncalls'] for r in rs if r.get('ncalls') is not None]
    zero = sum(1 for r in rs if r['input_tokens'] == 0)
    print(f"{name}: n={n} solved={ok} ({100*ok/n:.1f}%) | per task: in={tin/n/1000:.0f}k cached={tc/n/1000:.0f}k out={to/n:.0f}"
          f" cost={c/n/1000:.1f}k wall={w/n:.1f}s (median {walls[n//2]:.0f}s; prep {sum((r.get('prep') or 0) for r in rs)/n:.1f}s,"
          f" check {sum((r.get('check_ms') or 0) for r in rs)/n:.0f}ms) cmds={sum(r['ncmd'] for r in rs)/n:.1f}"
          + (f" calls={sum(calls)/len(calls):.1f}" if calls else "") + (f" noAI={zero}" if zero else "")
          + f" with429={sum(1 for r in rs if r['_n429'])}"
          f" | per SOLVED: cost={c/max(ok,1)/1000:.1f}k wall={w/max(ok,1):.1f}s tokens={(tin+to)/max(ok,1)/1000:.0f}k")
    return dict(n=n, ok=ok, cost=c, wall=w, tok=tin + to)


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    ids = None
    if '--ids' in sys.argv:
        f = sys.argv[sys.argv.index('--ids') + 1]; args.remove(f)
        ids = set(l.strip() for l in open(f) if l.strip())
    data = {d: load(d) for d in args}
    if ids is not None:
        data = {d: {k: v for k, v in rs.items() if k in ids} for d, rs in data.items()}
    if '--no429' in sys.argv:
        bad = set(k for rs in data.values() for k, v in rs.items() if v['_n429'])
        data = {d: {k: v for k, v in rs.items() if k not in bad} for d, rs in data.items()}
    if '--common' in sys.argv:
        common = set.intersection(*[set(rs) for rs in data.values()])
        data = {d: {k: v for k, v in rs.items() if k in common} for d, rs in data.items()}
    res = {}
    for d, rs in data.items():
        res[d] = summ(os.path.basename(d.rstrip('/')), list(rs.values()))
    ds = list(res)
    if len(ds) >= 2 and res[ds[0]]:
        b = res[ds[0]]
        for d in ds[1:]:
            x = res[d]
            if not x:
                continue
            def red(k):
                return 100 * (1 - (x[k] / max(x['ok'], 1)) / (b[k] / max(b['ok'], 1)))
            print(f"{os.path.basename(d.rstrip('/'))} vs {os.path.basename(ds[0].rstrip('/'))}: cost/solved {red('cost'):+.1f}%"
                  f" reduction, wall/solved {red('wall'):+.1f}% reduction, tokens/solved {red('tok'):+.1f}% reduction")
