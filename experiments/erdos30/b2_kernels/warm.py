"""Warm start: resample the best K-kernel certificate at m0 to m (piecewise-constant density,
re-binned), then run the same L-BFGS-B as opt2.py.  Usage: warm.py K m0 m L"""
import sys, json, glob, time
import numpy as np
from scipy.optimize import minimize
from opt2 import value_grad, unpack

K, m0, m, L = map(int, sys.argv[1:5])
best = None
for f in sorted(glob.glob('sweep*.jsonl')):
    for line in open(f):
        d = json.loads(line)
        if (d['K'], d['m'], d['L']) == (K, m0, L) and (best is None or d['ab'] < best['ab']): best = d
t = time.time()
h = (m + 1) // 2
th = []
for p in best['ps']:
    c0 = np.concatenate([[0], np.cumsum(p)])           # CDF on grid i/m0
    c = np.interp(np.arange(m + 1) / m, np.arange(m0 + 1) / m0, c0)
    q = np.maximum(np.diff(c), 1e-12); q = (q + q[::-1]) / 2
    th.append(np.log(q[:h]) - np.log(q[:h]).max())
lam = np.array(best['lam'])
th = np.concatenate(th + [np.log(lam[1:] / lam[0])])
r = minimize(value_grad, th, args=(K, m, L), jac=True, method='L-BFGS-B',
             options=dict(maxiter=8000, maxcor=30, ftol=1e-15, gtol=1e-10))
ps, lam = unpack(r.x, K, m)
print(json.dumps(dict(K=K, m=m, L=L, ab=r.fun, sqrt_ab=r.fun ** .5, lam=lam.tolist(),
                      ps=[p.tolist() for p in ps], secs=round(time.time() - t, 1),
                      warm_from=m0)), flush=True)
