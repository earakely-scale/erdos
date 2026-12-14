#!/usr/bin/env python3
"""Hill-climb over ALL maximum-cardinality rules (any X-dependent tie-break) on the graphs that admit
no edge-consistent maximum rule (C4, C6 and the five 5-vertex ones), heterogeneous retention pi.
Reports the largest LP value max_w sum rho gamma^2 w / alpha_w found (clique value <=> <= 1)."""
import sys, random
from maxrule_lp import setup, climb
OBS = {
 'C4': (4, [(0, 1), (0, 2), (1, 3), (2, 3)]),
 'C6': (6, [(0, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 5)]),
 'K23': (5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)]),
 'C4+pend': (5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4)]),
 'g5c': (5, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (3, 4)]),
 'g5d': (5, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]),
 'g5e': (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 4), (3, 4)]),
 'C5': (5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]),
}
rng = random.Random(int(sys.argv[1])); starts = int(sys.argv[2]); iters = int(sys.argv[3])
for name, (n, E) in OBS.items():
    adj, M, A = setup(n, E); best = (0, None)
    for s in range(starts):
        pi = [rng.choice([0.03, 0.1, 0.3, 0.5, 0.7, 0.9, 0.97, rng.random()]) for _ in range(n)]
        v, f = climb(n, M, A, pi, rng, iters)
        if v > best[0]: best = (v, pi)
    print(f'{name}: best LP value {best[0]:.9f} at pi={[round(x,3) for x in best[1]]}', flush=True)
