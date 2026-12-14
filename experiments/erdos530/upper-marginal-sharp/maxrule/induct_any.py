#!/usr/bin/env python3
"""Variant of induct_test.py: does SOME vertex v (with x' optimal for G-v) satisfy the naive induction step?"""
import sys, random
import numpy as np
from ec_sat import connected
from induct_test_lib import Psi, Ealpha
rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); nmax = int(sys.argv[3])
none_ok = 0; tot = 0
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
    tot += 1; ok = False
    for v in range(n):
        PsiGv, xp = Psi(n, adj, [u for u in range(n) if u != v], a, c, rng)
        S_near = sum(a[u] * np.sqrt(c[u] * xp[u]) for u in range(n) if adj[v] >> u & 1)
        gain = 0.0
        for X in range(1 << n):
            if X >> v & 1: continue
            pr = np.prod([pi[u] if X >> u & 1 else 1 - pi[u] for u in range(n) if u != v])
            gain += pr * max(a[v] - (alpha[X] - alpha[X & ~adj[v]]), 0)
        if pi[v] * gain <= (np.sqrt(a[v] ** 2 * c[v] + S_near ** 2) - S_near) * (1 + 1e-6): ok = True; break
    if not ok: none_ok += 1
print(f'tested {tot}: graphs where no vertex satisfies the naive step = {none_ok}')
