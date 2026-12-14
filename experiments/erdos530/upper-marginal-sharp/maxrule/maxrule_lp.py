#!/usr/bin/env python3
"""Clique constant for MAXIMUM-cardinality rules with heterogeneous retention.
Retain v independently with prob pi_v; rule f(X) = some maximum independent set of G[X].
gamma_v = P(v in f(X_{-v}+v)), rho_v = pi_v(2-pi_v).  Clique value <=> rho*gamma^2 in STAB(G)
<=> LP  max sum_v rho_v gamma_v^2 w_v  s.t. w(I)<=1 for every maximal independent I, w>=0  is <= 1.
(The q->0 limit of a clique blow-up of H with sizes t_i/q is exactly this with pi_i = 1-exp(-t_i).)
Modes: all-orders lex tie-breaks + random O-dependent tie-breaks + hill-climb over rules."""
import sys, itertools, random
import numpy as np
from scipy.optimize import linprog
from ec_sat import mis_list, connected, canon

def setup(n, E):
    adj = [0] * n
    for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
    M = {X: mis_list(n, adj, X) for X in range(1 << n)}
    # maximal independent sets of G
    ind = [I for I in range(1 << n) if all(not (adj[v] & I) for v in range(n) if I >> v & 1)]
    maxl = [I for I in ind if all((I >> v & 1) or (adj[v] & I) for v in range(n))]
    A = np.array([[I >> v & 1 for v in range(n)] for I in maxl], float)
    return adj, M, A

def gammas(n, f, pi):
    g = np.zeros(n)
    for v in range(n):
        for X in range(1 << n):
            if X >> v & 1: continue
            if not (f[X | 1 << v] >> v & 1): continue
            p = 1.0
            for u in range(n):
                if u == v: continue
                p *= pi[u] if X >> u & 1 else 1 - pi[u]
            g[v] += p
    return g

def lpval(n, A, f, pi):
    g = gammas(n, f, pi)
    c = np.array([pi[v] * (2 - pi[v]) * g[v] ** 2 for v in range(n)])
    r = linprog(-c, A_ub=A, b_ub=np.ones(len(A)), bounds=[(0, None)] * n, method='highs')
    return -r.fun

def lex_rule(n, M, order):
    rank = {v: i for i, v in enumerate(order)}
    def key(I): return sorted(rank[v] for v in range(n) if I >> v & 1)
    return {X: min(M[X], key=key) for X in M}

def rand_rule(M, rng):
    return {X: rng.choice(M[X]) for X in M}

def climb(n, M, A, pi, rng, iters):
    f = rand_rule(M, rng); best = lpval(n, A, f, pi)
    multi = [X for X in M if len(M[X]) > 1]
    if not multi: return best, f
    for _ in range(iters):
        X = rng.choice(multi); old = f[X]
        f[X] = rng.choice([I for I in M[X] if I != old])
        val = lpval(n, A, f, pi)
        if val >= best - 1e-12: best = val
        else: f[X] = old
    return best, f

if __name__ == '__main__':
    nmax = int(sys.argv[1]); trials = int(sys.argv[2]); seed = int(sys.argv[3])
    rng = random.Random(seed)
    worst = (0, None)
    for n in range(2, nmax + 1):
        pairs = list(itertools.combinations(range(n), 2)); seen = set(); graphs = []
        for mask in range(1 << len(pairs)):
            E = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            if not connected(n, E): continue
            c = canon(n, E)
            if c not in seen: seen.add(c); graphs.append(list(c))
        for E in graphs:
            adj, M, A = setup(n, E)
            orders = list(itertools.permutations(range(n))) if n <= 4 else [tuple(rng.sample(range(n), n)) for _ in range(6)]
            for t in range(trials):
                pi = [rng.choice([0.05, 0.2, 0.4, 0.6, 0.8, 0.95, rng.random()]) for _ in range(n)]
                vals = [lpval(n, A, lex_rule(n, M, o), pi) for o in orders]
                vals += [lpval(n, A, rand_rule(M, rng), pi) for _ in range(4)]
                v = max(vals)
                if v > worst[0]: worst = (v, (n, E, pi))
                if v > 1 + 1e-9: print('VIOLATION', v, n, E, pi, flush=True)
        print(f'n={n} graphs={len(graphs)} worst so far {worst[0]:.6f} at {worst[1]}', flush=True)
