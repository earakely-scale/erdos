"""Exact-arithmetic check of the best certificate per (K, m, L) in the sweep files:
re-solve the boundary QP for the stored kernels, rationalise (p, lam, w) with denominator
1e9, raise w if needed so every covering inequality holds exactly, and print exact sqrt(ab)
(an upper bound for the Hou-Zhao constant of that certificate)."""
import json, sys, glob
import numpy as np
from hz import ab, exact_check

rows = {}
for f in sorted(glob.glob('sweep*.jsonl')):
    for line in open(f):
        d = json.loads(line); k = (d['K'], d['m'], d['L'])
        if k not in rows or d['ab'] < rows[k]['ab']: rows[k] = d
print('K  m  L   sqrt(ab) float      sqrt(ab) exact-rational cert   min covering')
for k in sorted(rows):
    d = rows[k]; ps = [np.array(p) for p in d['ps']]
    a, b, ws, mc = ab(ps, d['lam'], d['L'])
    E, cov = exact_check(ps, d['lam'], ws, d['L'])
    print(f"{k[0]}  {k[1]:2d} {k[2]}   {d['sqrt_ab']:.10f}   {float(E) ** .5:.10f}   {float(cov):.12f}")
