#!/usr/bin/env python3
"""NOTES §11 (variant arg 5: 1 = add f(S); 2 = also f(T); 3 = then any vertex of V): test a concrete repair of the two-copy set for non-edge-consistent rules.
Outcome (X, X'): K = {v : v in f(X_{-v}+v) and v in f(X'_{-v}+v)}, C = K&X&X', A = K&(X-X'), B = K&(X'-X).
J_X = C + A + (B minus N(A)), then add vertices of f(X) not adjacent to J (fixed scan order);
J_X' is the mirror; J = J_X or J_X' with probability 1/2 each.  Need P(v in J) >= rho_v gamma_v^2 for all v."""
import sys, random, itertools
VARIANT = int(sys.argv[5]) if len(sys.argv) > 5 else 1
from ec_sat import mis_list, connected

def indep_subsets(n, adj, X):
    out = []
    for I in range(1 << n):
        if I & ~X: continue
        if any((I >> v & 1) and (adj[v] & I) for v in range(n)): continue
        out.append(I)
    return out

def test(n, adj, f, pi):
    N = 1 << n
    PX = []
    for X in range(N):
        p = 1.0
        for v in range(n): p *= pi[v] if X >> v & 1 else 1 - pi[v]
        PX.append(p)
    gam = [0.0] * n
    for v in range(n):
        for X in range(N):
            if X >> v & 1: continue
            if f[X | 1 << v] >> v & 1:
                gam[v] += PX[X] / (1 - pi[v]) if pi[v] < 1 else 0
    # in-K indicator: v in f(X_{-v}+v)
    inK = [[(f[X | 1 << v] >> v) & 1 for v in range(n)] for X in range(N)]
    PJ = [0.0] * n
    def nbr(S):
        m = 0
        for v in range(n):
            if S >> v & 1: m |= adj[v]
        return m
    for X in range(N):
        for Xp in range(N):
            pr = PX[X] * PX[Xp]
            K = sum(1 << v for v in range(n) if inK[X][v] and inK[Xp][v])
            R = X | Xp; K &= R
            for (S, T) in ((X, Xp), (Xp, X)):
                C = K & S & T; A = K & S & ~T; B = K & T & ~S
                J = C | A | (B & ~nbr(A))
                for u in range(n):
                    if (f[S] >> u & 1) and not (J >> u & 1) and not (adj[u] & J): J |= 1 << u
                if VARIANT >= 2:
                    for u in range(n):
                        if (f[T] >> u & 1) and not (J >> u & 1) and not (adj[u] & J): J |= 1 << u
                if VARIANT >= 3:
                    for u in range(n):
                        if not (J >> u & 1) and not (adj[u] & J): J |= 1 << u
                assert not (nbr(J) & J)
                for v in range(n):
                    if J >> v & 1: PJ[v] += pr / 2
    worst = max(pi[v] * (2 - pi[v]) * gam[v] ** 2 - PJ[v] for v in range(n))
    return worst

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2]); nmax = int(sys.argv[3]); mode = sys.argv[4]
    bad = 0; tot = 0; worst_all = -1
    for t in range(trials):
        n = rng.randint(3, nmax); p = rng.choice([0.3, 0.5, 0.7])
        E = [(u, w) for u in range(n) for w in range(u + 1, n) if rng.random() < p]
        if not connected(n, E): continue
        adj = [0] * n
        for u, w in E: adj[u] |= 1 << w; adj[w] |= 1 << u
        if mode == 'max':
            f = {X: rng.choice(mis_list(n, adj, X)) for X in range(1 << n)}
        else:
            f = {X: rng.choice(indep_subsets(n, adj, X)) for X in range(1 << n)}
        pi = [rng.choice([0.1, 0.3, 0.5, 0.8, rng.random()]) for _ in range(n)]
        w = test(n, adj, f, pi); tot += 1
        worst_all = max(worst_all, w)
        if w > 1e-12: bad += 1
    print(f'mode={mode} tested {tot}: repair falls short for some vertex in {bad}; worst shortfall {worst_all:.6f}')
