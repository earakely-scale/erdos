"""Per-rule check on C5 / C7 with unit weights. [numerical]

Despite the file name, nothing here is exact.  Step 1 SAMPLES generic MWIS_c rules (see
allrules.sample_rules; the count printed is a sampled lower bound, not an enumeration).  Step 2
maximises R(pi) = sum_i rho_i g_i^2 / alpha(H) over pi in [0.0025, 0.9975]^n for every sampled
rule by Nelder-Mead from 4 random starts (pi = sigmoid(x), x clipped to [-6, 6]).

Usage: python3 -B c5exact.py GRAPH SAMPLES     (C5 20000: ~10-20 s; C7 200000: ~4-6 min)
"""
import os
import sys
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from allrules import graph, setup, sample_rules

name = sys.argv[1]; samples = int(sys.argv[2])
rng = np.random.default_rng(7)
n, E = graph(name)
IS, M, bits, ISbits = setup(n, E)
alpha = ISbits.sum(1).max()
rules, skipped = sample_rules(n, M, ISbits, samples, rng)
print(f"{name}: {len(rules)} distinct generic MWIS_c rules found in {samples} samples "
      f"({skipped} samples skipped for a near-tie) [sampled, not exhaustive]", flush=True)


def R(x, F):
    pi = 1 / (1 + np.exp(-x))
    PT = np.prod(np.where(bits > 0, pi, 1 - pi), axis=1)
    g = (PT[:, None] * ISbits[F]).sum(0) / pi
    return float((pi * (2 - pi) * g * g).sum()) / alpha


best = []
for F in rules.values():
    top = 0
    for st in range(4):
        x0 = rng.normal(0, 1.5, n)
        r = minimize(lambda x: -R(np.clip(x, -6, 6), F), x0, method="Nelder-Mead",
                     options={"maxiter": 3000, "xatol": 1e-6, "fatol": 1e-10})
        top = max(top, -r.fun)
    best.append(top)
best = np.array(best)
print(f"{name}: max over sampled rules and pi in [0.0025, 0.9975]^n of R = {best.max()!r}; "
      f"min over rules of the per-rule max = {best.min()!r}; rules with max R > 0.99: "
      f"{int((best > 0.99).sum())} of {len(best)}", flush=True)
print(f"{name}: max R <= 1 + 1e-9: {best.max() <= 1 + 1e-9}", flush=True)
