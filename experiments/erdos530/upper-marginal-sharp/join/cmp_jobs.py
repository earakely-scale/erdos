#!/usr/bin/env python3
# compare job files of a rerun dir with the original jobs dir: leaves and stats
import json, sys, os
orig, new = sys.argv[1], sys.argv[2]
ids = sorted(int(f[4:9]) for f in os.listdir(new) if f.startswith('job_'))
same = 0; tot = {}
for k in ids:
    a = json.load(open(os.path.join(orig, 'job_%05d.json' % k))); b = json.load(open(os.path.join(new, 'job_%05d.json' % k)))
    ok = a['leaves'] == b['leaves'] and a['stats'] == b['stats']
    same += ok
    for s, v in b['stats'].items(): tot[s] = tot.get(s, 0) + v
    if not ok: print('job', k, 'DIFFERENT', len(a['leaves']), len(b['leaves']), a['stats'], b['stats'])
print('jobs', len(ids), 'identical leaves and stats:', same, '/', len(ids))
print('totals over these jobs', tot, 'rules', sum(len(json.load(open(os.path.join(new, 'job_%05d.json' % k)))['leaves']) for k in ids))
