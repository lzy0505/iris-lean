#!/usr/bin/env python3
"""Compare several arms that ran the same tasks at the same time.

usage: fairstats.py REF_DIR DIR... [--no429] [--ids FILE]

Tasks solved by every arm (with --no429: and rate-limited in none).  Per arm: mean wall time and cost per
task, and the reduction against REF_DIR with a 95 % paired bootstrap interval (tasks resampled)."""
import random, sys
import stats as S


def main():
    a = sys.argv[1:]
    no429 = "--no429" in a
    ids = set(l.strip() for l in open(a[a.index("--ids") + 1])) if "--ids" in a else None
    dirs = [x for i, x in enumerate(a) if not x.startswith("--") and (i == 0 or a[i - 1] != "--ids")]
    runs = [S.load(d) for d in dirs]
    common = set(runs[0])
    for r in runs[1:]:
        common &= set(r)
    if ids is not None:
        common &= ids
    ntask = len(common)
    solved = [sum(1 for k in common if r[k]["ok"]) for r in runs]
    keep = sorted(k for k in common if all(r[k]["ok"] for r in runs) and not (no429 and any(r[k]["_n429"] for r in runs)))
    print(f"tasks run by all arms: {ntask}; solved by all{' and rate-limited in none' if no429 else ''}: {len(keep)}")
    if not keep:
        for d, ok in zip(dirs, solved):
            print(f"{d.rstrip('/').split('/')[-1]:34s} {ok:4d}/{ntask:<3d}")
        return
    rnd = random.Random(1)
    boots = [[rnd.choice(keep) for _ in keep] for _ in range(4000)]
    ref = runs[0]

    def red(r, f, ks):
        return 100 * (1 - sum(f(r[k]) for k in ks) / sum(f(ref[k]) for k in ks))
    print(f"{'arm':34s} {'solved':>8s} {'wall s':>8s} {'cost':>8s} {'calls':>6s}   wall reduction vs first      cost reduction vs first")
    for d, r, ok in zip(dirs, runs, solved):
        n = len(keep)
        w = sum(S.wall(r[k]) for k in keep) / n; c = sum(S.cost(r[k]) for k in keep) / n
        calls = [r[k].get("ncalls") for k in keep]
        cl = f"{sum(calls) / n:6.2f}" if all(x is not None for x in calls) else "     -"
        line = f"{d.rstrip('/').split('/')[-1]:34s} {ok:4d}/{ntask:<3d} {w:8.1f} {c / 1000:7.1f}k {cl}"
        if r is not ref:
            for f in (S.wall, S.cost):
                bs = sorted(red(r, f, b) for b in boots)
                line += f"   {red(r, f, keep):5.1f} % [{bs[100]:5.1f}, {bs[3899]:5.1f}]   "
        print(line)
        short = sum(1 for k in keep if r[k].get("imputed_calls"))
        if short:
            print(f"{'':34s} (usage of the last call imputed in {short} sessions)")


if __name__ == "__main__":
    main()
