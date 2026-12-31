#!/usr/bin/env python3
"""openstates.py TREE REPLAY.json [N]: print the goals left open by first-call candidates (design aid, no AI)."""
import json, sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import iplib
from concurrent.futures import ThreadPoolExecutor
tree, rp = sys.argv[1], sys.argv[2]
N = int(sys.argv[3]) if len(sys.argv) > 3 else 30
tasks = {t['id']: t for t in json.load(open(tree + '/tasks.json'))}
rows = [x for x in json.load(open(rp)) if not x['ok'] and (x.get('err') or '').startswith(('OPEN', '(end'))]
seen, pick = set(), []
random.Random(3).shuffle(rows)
for x in rows:
    if x['id'] in seen:
        continue
    seen.add(x['id']); pick.append(x)
pick = pick[:N]


def go(x):
    t = tasks[x['id']]
    src = open(f'{tree}/{t["pkg"]}/{t["file"]}', 'rb').read()
    decl, holes = iplib.decl_and_holes(src, t)
    c = x['cand'] if isinstance(x['cand'], list) else [x['cand']]
    return x, iplib.run_ipx(tree, t, iplib.task_prefix(tree, t, src), decl, holes, [c])


with ThreadPoolExecutor(5) as ex:
    for x, r in ex.map(go, pick):
        print('=====', x['id'], 'call', x.get('call'))
        res = (r.get('results') or [{}])[0]
        sc = (res.get('scripts') or [''])[0].split('\n')
        print('   script tail:', ' ⏎ '.join(s.strip() for s in sc[-4:])[:300])
        for f in res.get('fails', [])[:2]:
            print('   ERR L%d `%s`: %s' % (f['line'], f['src'][:80], f['msg'][:150].replace('\n', ' ')))
            print('      ' + f['state'][-500:].replace('\n', '\n      '))
        for o in res.get('open', [])[:2]:
            print('   OPEN\n      ' + o[-600:].replace('\n', '\n      '))
