#!/usr/bin/env python3
"""NOTES §10: test the naive induction step for the dual form.
v = heaviest vertex, x' = optimizer of Psi(G-v) (SLSQP over STAB via maximal-independent-set mixture weights).
Step holds iff  pi_v E(a_v - Delta)_+  <=  sqrt(a_v^2 c_v + S_near^2) - S_near.
Also reports whether the dual-form target E alpha_a <= Psi(a) itself holds (it is equivalent to the clique value)."""
import sys, random
import numpy as np
from scipy.optimize import minimize
from ec_sat import connected

def Psi(n, adj, verts, a, c, rng):
    # maximize sum a sqrt(c x) over x = sum lambda_I 1_I, I maximal independent in G[verts]
    vs = list(verts)
    if not vs: return 0.0, np.zeros(n)
    mask = sum(1 << v for v in vs)
    ind = [I for I in range(1 << n) if not (I & ~mask) and all(not (adj[u] & I) for u in range(n) if I >> u & 1)]
    maxl = [I for I in ind if all((I >> u & 1) or (adj[u] & I) for u in vs)]
    B = np.array([[I >> u & 1 for u in range(n)] for I in maxl], float)
    def f(lam):
        lam = np.abs(lam); lam = lam / lam.sum()
        x = lam @ B
        return -np.sum(a * np.sqrt(c * np.maximum(x, 0)))
    best = None
    for s in range(6):
        l0 = np.array([rng.random() for _ in maxl]) + 1e-3
        r = minimize(f, l0, method='Nelder-Mead' if len(maxl) == 1 else 'Powell', options=({'maxiter': 4000, 'xatol': 1e-9, 'fatol': 1e-12} if len(maxl) == 1 else {'maxiter': 4000, 'xtol': 1e-9, 'ftol': 1e-12}))
        if best is None or r.fun < best.fun: best = r
    lam = np.abs(best.x); lam = lam / lam.sum()
    return -best.fun, lam @ B

def Ealpha(n, adj, pi, a, keep):
    N = 1 << n; tot = 0.0
    alpha = np.zeros(N)
    for X in range(1, N):
        v = (X & -X).bit_length() - 1
        alpha[X] = max(alpha[X & ~(1 << v)], a[v] + alpha[X & ~(1 << v) & ~adj[v]])
    for X in range(N):
        if X & ~keep: continue
        p = 1.0
        for u in range(n):
            if keep >> u & 1: p *= pi[u] if X >> u & 1 else 1 - pi[u]
        tot += p * alpha[X]
    return tot, alpha

