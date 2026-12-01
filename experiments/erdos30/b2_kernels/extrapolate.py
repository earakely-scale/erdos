"""Table of best ab per (K, m) at L = 4 and least-squares extrapolations in m."""
import json, glob
import numpy as np
best = {}
for f in sorted(glob.glob('sweep*.jsonl')):
    for line in open(f):
        d = json.loads(line)
        k = (d['K'], d['m'], d['L'])
        if k not in best or d['ab'] < best[k]: best[k] = d['ab']
print('K  m  L   ab            sqrt(ab)      m^2*(ab-8/9)')
for k in sorted(best):
    v = best[k]; print(f"{k[0]}  {k[1]:2d} {k[2]}   {v:.10f}  {v**.5:.10f}  {k[1]**2*(v-8/9):.4f}")
for K in (1, 2, 3, 4):
    pts = sorted((m, v) for (k, m, L), v in best.items() if k == K and L == 4 and m >= 16)
    if len(pts) < 3: continue
    m = np.array([p[0] for p in pts], float); v = np.array([p[1] for p in pts])
    for name, cols in (('c + d/m^2 + e/m^3', [m**0, m**-2., m**-3.]), ('c + d/m + e/m^2', [m**0, 1/m, m**-2.])):
        A = np.vstack(cols).T; coef, *_ = np.linalg.lstsq(A, v, rcond=None)
        print(f"K={K} m in {m.astype(int).tolist()}: fit {name}: c = {coef[0]:.6f} (8/9 = {8/9:.6f}), max resid {np.abs(A@coef-v).max():.1e}")
