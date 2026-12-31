#!/usr/bin/env python3
"""Print a compact trace of a codex run. usage: showrun.py RESULTDIR [maxlen]"""
import json, sys
d=sys.argv[1]; ml=int(sys.argv[2]) if len(sys.argv)>2 else 400
for l in open(f'{d}/events.jsonl'):
    try: e=json.loads(l)
    except Exception: continue
    if e['type']=='item.completed':
        it=e['item']
        if it['type']=='command_execution':
            c=it.get('command','')
            if c.startswith('/bin/bash -lc '): c=c[14:]
            print('$',c[:ml].replace('\n','\n  '))
            print('  =>',(it.get('aggregated_output') or '')[:ml].replace('\n','\n     '))
        elif it['type'] in('agent_message','reasoning'):
            print(it['type'].upper()+':',str(it.get('text',''))[:ml])
        elif it['type']=='file_change': print('FILE_CHANGE')
    elif e['type']=='turn.completed': print(e['usage'])
