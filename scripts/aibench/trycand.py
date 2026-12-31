#!/usr/bin/env python3
"""trycand.py TREE TASK_ID  (candidates on stdin separated by ---): run the engine once, print the tool-style output."""
import json, sys, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import iplib
tree, tid = sys.argv[1], sys.argv[2]
t = [x for x in json.load(open(tree + '/tasks.json')) if x['id'] == tid][0]
src = open(f'{tree}/{t["pkg"]}/{t["file"]}', 'rb').read()
decl, holes = iplib.decl_and_holes(src, t)
cands = [[c.strip('\n')] for c in sys.stdin.read().split('\n---\n')]
t0 = time.time()
prefix = iplib.task_prefix(tree, t, src)
r = iplib.run_ipx(tree, t, prefix, decl, holes, cands)
print('%.2fs' % (time.time() - t0), {k: v for k, v in r.items() if k != 'results'})
for x in r.get('results', []):
    print('OK' if x.get('ok') else 'FAIL', x.get('notes'))
    for f in x.get('fails', []):
        print('  ERR L%d `%s`: %s' % (f['line'], f['src'][:100], f['msg'][:400]))
        if f.get('hint'): print('  HINT:', f['hint'].replace('\n', '\n    '))
        if f.get('lemmas'): print('  lemmas:', f['lemmas'].replace('\n', '\n    '))
        print('  state:', f['state'][-500:].replace('\n', '\n    '))
    for o in x.get('open', []):
        print('  OPEN', o[-600:].replace('\n', '\n    '))
    if x.get('ok') or x.get('notes'):
        print('  script:', x['scripts'][0].replace('\n', '\n    '))
