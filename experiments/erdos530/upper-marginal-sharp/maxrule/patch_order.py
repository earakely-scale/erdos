#!/usr/bin/env python3
"""NOTES §11 variant 4: resolve each conflict edge (A-B) by dropping its endpoint that is later in a priority
order sigma, then augment greedily along sigma to a maximal independent set of G; average over ALL orders sigma
(and both mirrors).  Need P(v in J) >= rho_v gamma_v^2."""
import sys, random, itertools
from ec_sat import mis_list, connected

def test(n, adj, f, pi):
    N = 1 << n
    PX = []
    for X in range(N):
        p = 1.0
        for v in range(n): p *= pi[v] if X >> v & 1 else 1 - pi[v]
        PX.append(p)
    gam = [sum(PX[X] / (1 - pi[v]) for X in range(N) if not (X >> v & 1) and (f[X | 1 << v] >> v & 1)) for v in range(n)]
    inK = [[(f[X | 1 << v] >> v) & 1 for v in range(n)] for X in range(N)]
    orders = list(itertools.permutations(range(n))); wt = 1.0 / len(orders)
    PJ = [0.0] * n
    for X in range(N):
        for Xp in range(N):
            pr = PX[X] * PX[Xp]
            K = sum(1 << v for v in range(n) if inK[X][v] and inK[Xp][v]) & (X | Xp)
            for o in orders:
                rank = {v: i for i, v in enumerate(o)}
                J = K
                for v in range(n):
                    if not (K >> v & 1): continue
                    for u in range(n):
                        if (adj[v] >> u & 1) and (K >> u & 1) and rank[u] < rank[v]:
                            J &= ~(1 << v); break
                for u in o:
                    if not (J >> u & 1) and not (adj[u] & J): J |= 1 << u
                for v in range(n):
                    if J >> v & 1: PJ[v] += pr * wt
    return max(pi[v] * (2 - pi[v]) * gam[v] ** 2 - PJ[v] for v in range(n))

rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); nmax = int(sys.argv[3])
bad = tot = 0; worst = -1
for t in range(trials):
    n = rng.randint(3, nmax); p = rng.choice([0.3, 0.5, 0.7])
    E = [(u, w) for u in range(n) for w in range(u + 1, n) if rng.random() < p]
    if not connected(n, E): continue
    adj = [0] * n
    for u, w in E: adj[u] |= 1 << w; adj[w] |= 1 << u
    f = {X: rng.choice(mis_list(n, adj, X)) for X in range(1 << n)}
    pi = [rng.choice([0.1, 0.3, 0.5, 0.8, rng.random()]) for _ in range(n)]
    s = test(n, adj, f, pi); tot += 1; worst = max(worst, s)
    if s > 1e-12: bad += 1
print(f'variant 4 (drop later endpoint in random order, augment): tested {tot}, short in {bad}, worst shortfall {worst:.6f}')
