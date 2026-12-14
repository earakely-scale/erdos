#!/usr/bin/env python3
"""Hill-climb over maximum-cardinality rules on named non-perfect graphs with even holes
(Petersen, antihole C7-bar, wheel W5, C5 and C4 glued on an edge, Moebius-Kantor-free small ones),
heterogeneous retention. Vectorized gamma. Prints the best clique-value LP ratio (violation <=> > 1)."""
import sys, random, itertools
import numpy as np
from scipy.optimize import linprog
from ec_sat import mis_list

def graph(name):
    if name == 'petersen':
        E = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
        return 10, E
    if name == 'C7bar':
        return 7, [(i, j) for i in range(7) for j in range(i + 1, 7) if (j - i) % 7 not in (1, 6)]
    if name == 'W5':
        return 6, [(i, (i + 1) % 5) for i in range(5)] + [(i, 5) for i in range(5)]
    if name == 'C5C4':
        return 7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (6, 1)]
    if name == 'C7chord':
        return 7, [(i, (i + 1) % 7) for i in range(7)] + [(0, 3)]
    if name == 'prism':
        return 6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]
    raise KeyError(name)

def run(name, starts, iters, rng):
    n, E = graph(name)
    adj = [0] * n
    for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
    N = 1 << n
    M = [mis_list(n, adj, X) for X in range(N)]
    ind = [I for I in range(N) if all(not (adj[v] & I) for v in range(n) if I >> v & 1)]
    maxl = [I for I in ind if all((I >> v & 1) or (adj[v] & I) for v in range(n))]
    A = np.array([[I >> v & 1 for v in range(n)] for I in maxl], float)
    Xs = np.arange(N)
    bits = np.array([(Xs >> v) & 1 for v in range(n)])  # n x N
    multi = [X for X in range(N) if len(M[X]) > 1]
    best_all = (0, None)
    for s in range(starts):
        pi = np.array([rng.choice([0.05, 0.2, 0.4, 0.6, 0.8, rng.random()]) for _ in range(n)])
        PX = np.prod(np.where(bits == 1, pi[:, None], 1 - pi[:, None]), axis=0)
        rho = pi * (2 - pi)
        F = np.array([rng.choice(M[X]) for X in range(N)])
        def val():
            g = np.empty(n)
            for v in range(n):
                sel = (bits[v] == 0)
                Xv = Xs[sel] | (1 << v)
                g[v] = np.sum(PX[sel] * ((F[Xv] >> v) & 1)) / (1 - pi[v])
            c = rho * g ** 2
            r = linprog(-c, A_ub=A, b_ub=np.ones(len(A)), bounds=[(0, None)] * n, method='highs')
            return -r.fun
        best = val()
        for _ in range(iters):
            X = rng.choice(multi); old = F[X]
            F[X] = rng.choice([I for I in M[X] if I != old])
            v = val()
            if v >= best - 1e-12: best = v
            else: F[X] = old
        if best > best_all[0]: best_all = (best, [round(x, 3) for x in pi])
        if best > 1 + 1e-9: print('VIOLATION', name, best, list(pi), flush=True)
    print(f'{name}: best {best_all[0]:.9f} at pi={best_all[1]}', flush=True)

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); starts = int(sys.argv[2]); iters = int(sys.argv[3])
    for name in sys.argv[4:]:
        run(name, starts, iters, rng)
