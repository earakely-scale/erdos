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

rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); nmax = int(sys.argv[3])
fails = 0; tfail = 0; tot = 0
for t in range(trials):
    n = rng.randint(3, nmax); p = rng.choice([0.3, 0.5, 0.7])
    E = [(u, w) for u in range(n) for w in range(u + 1, n) if rng.random() < p]
    if not connected(n, E): continue
    adj = [0] * n
    for u, w in E: adj[u] |= 1 << w; adj[w] |= 1 << u
    pi = np.array([rng.choice([0.1, 0.3, 0.5, 0.8, rng.random()]) for _ in range(n)])
    a = np.array([rng.choice([1.0, rng.random() * 3 + 0.1]) for _ in range(n)])
    c = pi / (2 - pi); full = (1 << n) - 1
    EA, alpha = Ealpha(n, adj, pi, a, full)
    PsiG, _ = Psi(n, adj, range(n), a, c, rng)
    tot += 1
    if EA > PsiG * (1 + 1e-6): tfail += 1; print('TARGET FAILS?', EA, PsiG, n, E, list(pi), list(a), flush=True)
    v = int(np.argmax(a)); keep = full & ~(1 << v)
    PsiGv, xp = Psi(n, adj, [u for u in range(n) if u != v], a, c, rng)
    S_near = sum(a[u] * np.sqrt(c[u] * xp[u]) for u in range(n) if adj[v] >> u & 1)
    # pi_v E (a_v - Delta)_+ over X subset of V-v
    gain = 0.0
    for X in range(1 << n):
        if X >> v & 1: continue
        pr = np.prod([pi[u] if X >> u & 1 else 1 - pi[u] for u in range(n) if u != v])
        D = alpha[X] - alpha[X & ~adj[v]]
        gain += pr * max(a[v] - D, 0)
    lhs = pi[v] * gain; rhs = np.sqrt(a[v] ** 2 * c[v] + S_near ** 2) - S_near
    if lhs > rhs * (1 + 1e-6): fails += 1
print(f'tested {tot}: dual target failures {tfail}; naive induction step (heaviest v, optimal x\') fails in {fails}')
