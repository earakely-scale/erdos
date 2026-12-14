"""Joint search over retention and weights on C5. [numerical]

For every sampled generic MWIS_c rule (allrules.sample_rules; a sampled lower bound on the rule
count, not an enumeration), maximise R(pi, w) = sum_i w_i rho_i g_i^2 / alpha_w(H) jointly over
pi in [0.0025, 0.9975]^n and w in [e^-6, e^6]^n by Nelder-Mead from STARTS random starts.

Usage: python3 -B c5weighted.py GRAPH SAMPLES [STARTS]     (C5 20000 2: ~35 s)
"""
import os
import sys
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from allrules import graph, setup, sample_rules

name = sys.argv[1]; samples = int(sys.argv[2]); starts = int(sys.argv[3]) if len(sys.argv) > 3 else 2
rng = np.random.default_rng(11)
n, E = graph(name)
IS, M, bits, ISbits = setup(n, E)
rules, skipped = sample_rules(n, M, ISbits, samples, rng)
print(f"{name}: {len(rules)} distinct generic MWIS_c rules found in {samples} samples "
      f"({skipped} skipped for a near-tie) [sampled, not exhaustive]", flush=True)


def R(z, F):
    z = np.clip(z, -6, 6)
    pi = 1 / (1 + np.exp(-z[:n])); w = np.exp(z[n:])
    PT = np.prod(np.where(bits > 0, pi, 1 - pi), axis=1)
    g = (PT[:, None] * ISbits[F]).sum(0) / pi
    return float((w * pi * (2 - pi) * g * g).sum()) / float((ISbits @ w).max())


top = (0, None)
for F in rules.values():
    for st in range(starts):
        r = minimize(lambda z: -R(z, F), rng.normal(0, 1.5, 2 * n), method="Nelder-Mead",
                     options={"maxiter": 6000, "xatol": 1e-7, "fatol": 1e-12})
        if -r.fun > top[0]:
            top = (-r.fun, r.x)
z = np.clip(top[1], -6, 6)
print(f"{name}: weighted max R = {top[0]!r} at pi {(1 / (1 + np.exp(-z[:n]))).round(4)} "
      f"w {np.exp(z[n:]).round(4)}", flush=True)
print(f"{name}: max R <= 1 + 1e-9: {top[0] <= 1 + 1e-9}", flush=True)
