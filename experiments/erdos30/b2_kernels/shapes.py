"""Shape diagnostics of the best K = 2 certificates: lam, a_r = m*sum p_r^2 per kernel, the
centre value m*p_r at the middle, and the half-mass width (fraction of [0,1] holding the
central half of the mass).  Converging numbers mean the kernels converge to fixed profiles."""
import json, glob
import numpy as np
best = {}
for f in sorted(glob.glob('sweep*.jsonl')):
    for line in open(f):
        d = json.loads(line)
        if d['K'] == 2 and d['L'] == 4 and (d['m'] not in best or d['ab'] < best[d['m']]['ab']):
            best[d['m']] = d
print(' m   kernel  lam      a_r=m*sum p^2   m*p(centre)  m*p(edge)  half-mass width')
for m in sorted(best):
    d = best[m]
    for r, (p, l) in enumerate(sorted(zip(d['ps'], d['lam']), key=lambda t: -t[1])):
        p = np.array(p); c = np.cumsum(p)
        lo = np.searchsorted(c, 0.25); hi = np.searchsorted(c, 0.75)
        print(f"{m:3d}   {r}     {l:.4f}   {m * p @ p:10.4f}     {m * p[m // 2]:9.4f}   {m * p[0]:8.4f}   {(hi - lo + 1) / m:.3f}")
