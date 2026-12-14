#!/usr/bin/env python3
"""Hill-climb over maximum-cardinality rules on random connected graphs (n = 6, 7) with heterogeneous
retention; prints the largest clique-value LP ratio found (violation <=> > 1)."""
import sys, random
from maxrule_lp import setup, climb
from ec_sat import connected
n = int(sys.argv[1]); graphs = int(sys.argv[2]); starts = int(sys.argv[3]); iters = int(sys.argv[4])
rng = random.Random(int(sys.argv[5])); worst = (0, None); done = 0
while done < graphs:
    p = rng.choice([0.3, 0.4, 0.5, 0.6])
    E = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < p]
    if not connected(n, E): continue
    done += 1
    adj, M, A = setup(n, E)
    for s in range(starts):
        pi = [rng.choice([0.05, 0.2, 0.4, 0.6, 0.8, rng.random()]) for _ in range(n)]
        v, f = climb(n, M, A, pi, rng, iters)
        if v > worst[0]: worst = (v, (E, [round(x, 3) for x in pi]))
        if v > 1 + 1e-9: print('VIOLATION', v, E, pi, flush=True)
    print(f'graph {done}: worst so far {worst[0]:.9f}', flush=True)
print('n', n, 'final worst', worst)
