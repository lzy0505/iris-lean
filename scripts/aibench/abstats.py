#!/usr/bin/env python3
"""Paired comparison of two result dirs (A = control, B = variant).
usage: abstats.py DIR_A DIR_B [--ids FILE] [--no429]

Per arm: solved, wall / cost / output tokens per solved task, model calls, checks, failed checks, first-check
solve rate.  Paired (tasks solved by both): mean difference B-A with a bootstrap 95% interval, and the ratio of
the means.  Low-variance metrics (output tokens, checks) matter most: wall time has a heavy tail."""
import json, sys, os, random, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stats as S


def checks(d, r):
    safe = ''.join(c if (c.isalnum() or c in '_.-') else '_' for c in r['id'])
    out = []
    try:
        for l in open(f'{d}/{safe}/iplog.jsonl'):
            x = json.loads(l)
            if x.get('kind') == 'check':
                out.append(x)
    except Exception:
        pass
    return out


FLOW = re.compile(r'^\s*(?:· )?(use|get|flat)\b', re.M)


def row(d, r):
    cs = checks(d, r)
    raw = "\n".join((c.get('raw') or '') for c in cs)
    lines = [l for l in raw.split("\n") if l.strip() and not l.strip().startswith('@')]
    return dict(wall=S.wall(r), cost=S.cost(r), out=r['output_tokens'], calls=r.get('ncalls') or 0,
                checks=len(cs), failed=sum(1 for c in cs if c.get('win') is None),
                first=bool(cs) and cs[0].get('win') is not None, tool=sum(c.get('dt') or 0 for c in cs),
                flow=len(FLOW.findall(raw)), lines=len(lines), n429=r.get('_n429', 0))


def boot(xs, n=4000, seed=1):
    rnd = random.Random(seed)
    m = len(xs)
    ms = sorted(sum(xs[rnd.randrange(m)] for _ in range(m)) / m for _ in range(n))
    return ms[int(0.025 * n)], ms[int(0.975 * n)]


def main():
    a = [x for x in sys.argv[1:] if not x.startswith('--')]
    da, db = a[0], a[1]
    ids = None
    if '--ids' in sys.argv:
        ids = set(open(sys.argv[sys.argv.index('--ids') + 1]).read().split())
        a = [x for x in a if x != sys.argv[sys.argv.index('--ids') + 1]]
    ra, rb = S.load(da), S.load(db)
    common = [k for k in ra if k in rb and (ids is None or k in ids)]
    if '--no429' in sys.argv:
        common = [k for k in common if not ra[k]['_n429'] and not rb[k]['_n429']]
    both = [k for k in common if ra[k].get('ok') and rb[k].get('ok')]
    A = {k: row(da, ra[k]) for k in common}
    B = {k: row(db, rb[k]) for k in common}
    print(f"tasks in both runs: {len(common)}   solved A {sum(bool(ra[k].get('ok')) for k in common)}"
          f"  B {sum(bool(rb[k].get('ok')) for k in common)}   solved by both: {len(both)}")
    mean = lambda X, f: sum(X[k][f] for k in both) / max(len(both), 1)
    med = lambda X, f: sorted(X[k][f] for k in both)[len(both) // 2] if both else 0
    print(f"{'per task solved by both':28s} {'A':>10s} {'B':>10s} {'B/A':>7s}   paired diff B-A (95% bootstrap)")
    for f, lab in (('wall', 'wall s'), ('cost', 'cost units'), ('out', 'output tokens'), ('checks', 'checks'),
                   ('failed', 'failed checks'), ('calls', 'model calls'), ('tool', 'tool time s')):
        ma, mb = mean(A, f), mean(B, f)
        lo, hi = boot([B[k][f] - A[k][f] for k in both]) if both else (0, 0)
        print(f"{lab:28s} {ma:10.2f} {mb:10.2f} {mb / ma if ma else 0:7.3f}   {mb - ma:+9.2f}  [{lo:+.2f}, {hi:+.2f}]")
    print(f"{'median wall s':28s} {med(A, 'wall'):10.2f} {med(B, 'wall'):10.2f}")
    fa = sum(A[k]['first'] for k in common) / max(len(common), 1)
    fb = sum(B[k]['first'] for k in common) / max(len(common), 1)
    print(f"{'first-check solve rate':28s} {fa:10.3f} {fb:10.3f}   (all {len(common)} common tasks)")
    fl = sum(B[k]['flow'] for k in common); ln = sum(B[k]['lines'] for k in common)
    print(f"B: flow steps {fl} of {ln} script lines ({100 * fl / max(ln, 1):.0f}%), tasks using them: "
          f"{sum(1 for k in common if B[k]['flow'])}/{len(common)};  429s: A {sum(A[k]['n429'] for k in common)} B {sum(B[k]['n429'] for k in common)}")
    wins = sum(1 for k in both if B[k]['wall'] < A[k]['wall'])
    print(f"B faster on {wins}/{len(both)} tasks")


if __name__ == '__main__':
    main()
