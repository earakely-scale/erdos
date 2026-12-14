#!/usr/bin/env python3
"""Dual form (NOTES §10): the clique value for ALL rules <=> for every a >= 0,
   E alpha_a(G_pi) <= max_{x in STAB(G)} sum_v a_v sqrt(c_v x_v),  c_v = pi_v/(2-pi_v).
Greedy orders sigma give x = rho*gamma_sigma^2 in STAB (two-copy proof), so mixtures lambda give the lower bound
   RHS >= Phi(lambda) = sum_v a_v pi_v sqrt(E_lambda gamma_{sigma,v}^2).
Test whether max_lambda Phi(lambda) >= E alpha_a(G_pi) (Frank-Wolfe over all n! orders)."""
import sys, itertools, random
import numpy as np
from ec_sat import connected

def run(n, E, pi, a, iters=400):
    adj = [0] * n
    for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
    N = 1 << n; Xs = np.arange(N)
    bits = np.array([(Xs >> v) & 1 for v in range(n)])
    PX = np.prod(np.where(bits == 1, np.array(pi)[:, None], 1 - np.array(pi)[:, None]), axis=0)
    # E alpha_a
    alpha = np.zeros(N)
    for X in range(1, N):
        v = (X & -X).bit_length() - 1
        alpha[X] = max(alpha[X & ~(1 << v)], a[v] + alpha[X & ~(1 << v) & ~adj[v]])
    Ealpha = float(PX @ alpha)
    orders = list(itertools.permutations(range(n)))
    G2 = np.zeros((len(orders), n))
    for k, o in enumerate(orders):
        # greedy along o: gamma_v = prod over earlier neighbours u of (1-pi_u)?  Not exactly (earlier neighbours may be blocked);
        # compute exactly by enumeration.
        gam = np.zeros(n)
        for X in range(N):
            chosen = 0
            for v in o:
                if X >> v & 1 and not (adj[v] & chosen): chosen |= 1 << v
            for v in range(n):
                if chosen >> v & 1: gam[v] += PX[X]
        G2[k] = (gam / np.array(pi)) ** 2
    lam = np.zeros(len(orders)); lam[0] = 1.0
    w = np.array(a) * np.array(pi)
    for t in range(iters):
        m = lam @ G2
        grad = G2 @ (w / (2 * np.sqrt(np.maximum(m, 1e-300))))
        k = int(np.argmax(grad)); step = 2 / (t + 3)
        lam = (1 - step) * lam; lam[k] += step
    Phi = float(w @ np.sqrt(lam @ G2))
    return Ealpha, Phi

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); trials = int(sys.argv[2])
    worst = (0, None)
    named = {'C4': (4, [(0, 1), (1, 2), (2, 3), (3, 0)]), 'C5': (5, [(i, (i + 1) % 5) for i in range(5)]),
             'P4': (4, [(0, 1), (1, 2), (2, 3)]), 'K23': (5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)])}
    for name, (n, E) in named.items():
        for t in range(trials):
            pi = [rng.choice([0.1, 0.3, 0.5, 0.7, 0.9, rng.random()]) for _ in range(n)]
            a = [rng.choice([1.0, rng.random() * 3]) for _ in range(n)]
            Ea, Phi = run(n, E, pi, a)
            r = Ea / Phi
            if r > worst[0]: worst = (r, name, [round(x, 3) for x in pi], [round(x, 3) for x in a])
        print(f'{name}: worst E alpha_a / max_lambda Phi so far = {worst[0]:.6f}  {worst[1:]}', flush=True)
