#!/usr/bin/env python3
"""NOTES §12: 'random-side' repair of the two-copy set for maximum rules.
Outcome (X, X'): K = {v : v in f(X_{-v}+v) and v in f(X'_{-v}+v)}, R = X|X'.  Every edge of G[K&R] joins
A = K&(X-X') to B = K&(X'-X) (a conflict edge).  J_conf = K&R minus, in each connected component of the conflict
graph, one side chosen by a fair coin.  J_conf is independent.  Mix: J = f(X) w.p. lam, J_conf w.p. 1-lam.
Reports s* = max_lam min_v P(v in J)/(rho_v gamma_v^2); s >= 1 is the clique value, s > 3/4 beats d(q) ~ 2q/3.
Args: seed starts iters [graphs...]"""
import sys, random
import numpy as np
from maxrule_lp import setup, gammas, climb, rand_rule
from climb_obstr_graphs import OBS

def pconf(n, adj, f, pi):
    N = 1 << n
    PX = np.ones(N)
    for X in range(N):
        for v in range(n): PX[X] *= pi[v] if X >> v & 1 else 1 - pi[v]
    inK = [sum(1 << v for v in range(n) if f[X | 1 << v] >> v & 1) for X in range(N)]
    P = np.zeros(n)
    for X in range(N):
        for Xp in range(N):
            pr = PX[X] * PX[Xp]
            if pr == 0: continue
            KR = inK[X] & inK[Xp] & (X | Xp)
            if not KR: continue
            # conflict components inside KR
            seen = 0
            for v in range(n):
                if not (KR >> v & 1) or (seen >> v & 1): continue
                comp = 1 << v; stack = [v]
                while stack:
                    u = stack.pop()
                    nb = adj[u] & KR & ~comp
                    for x in range(n):
                        if nb >> x & 1: comp |= 1 << x; stack.append(x)
                seen |= comp
                wt = 1.0 if comp == (1 << v) else 0.5
                for x in range(n):
                    if comp >> x & 1: P[x] += pr * wt
    return P

def best_s(n, f, pi, Pc):
    g = gammas(n, f, pi)
    tgt = np.array([pi[v] * (2 - pi[v]) * g[v] ** 2 for v in range(n)])
    pf = np.array([pi[v] * g[v] for v in range(n)])
    best = (-1, None)
    for lam in np.linspace(0, 1, 201):
        s = min(((lam * pf[v] + (1 - lam) * Pc[v]) / tgt[v]) for v in range(n) if tgt[v] > 1e-15)
        if s > best[0]: best = (s, lam)
    return best

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); starts = int(sys.argv[2]); iters = int(sys.argv[3])
    names = sys.argv[4:] or list(OBS)
    for name in names:
        n, E = OBS[name]; adj, M, A = setup(n, E)
        worst = (9, None, None)
        for s in range(starts):
            pi = [rng.choice([0.03, 0.1, 0.3, 0.5, 0.7, 0.9, rng.random()]) for _ in range(n)]
            if iters > 0: _, f = climb(n, M, A, pi, rng, iters)
            else: f = rand_rule(M, rng)
            sv, lam = best_s(n, f, pi, pconf(n, adj, f, pi))
            if sv < worst[0]: worst = (sv, lam, [round(x, 3) for x in pi])
        print(f'{name}: worst s* = {worst[0]:.5f} (lam {worst[1]:.3f}) at pi={worst[2]}', flush=True)
