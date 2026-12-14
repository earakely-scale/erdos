#!/usr/bin/env python3
"""Test whether every connected graph on n vertices WITHOUT an induced C4 admits an edge-consistent
maximum-cardinality rule (graphs with an induced C4 have none: C4 is UNSAT and the property is hereditary).
Also re-confirms that every UNSAT graph on <= 5 vertices contains an induced C4."""
import sys, itertools
from ec_sat import solve, connected, canon

def has_induced_c4(n, E):
    S = set(map(frozenset, E))
    for a, b, c, d in itertools.permutations(range(n), 4):
        if a < b and a < c and a < d and b < d:  # cycle a-b-c-d-a, each 4-cycle once
            if all(frozenset(e) in S for e in ((a, b), (b, c), (c, d), (d, a))) and \
               frozenset((a, c)) not in S and frozenset((b, d)) not in S:
                return True
    return False

n = int(sys.argv[1])
pairs = list(itertools.combinations(range(n), 2))
seen = set(); tot = bad = c4 = c4sat = 0
for mask in range(1 << len(pairs)):
    E = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
    if not connected(n, E): continue
    hc4 = has_induced_c4(n, E)
    if hc4 and n > 5: continue
    c = canon(n, E)
    if c in seen: continue
    seen.add(c)
    ok = solve(n, list(c))
    if hc4:
        c4 += 1; c4sat += ok
        continue
    tot += 1
    if not ok:
        bad += 1; print('UNSAT without induced C4:', list(c), flush=True)
print(f'n={n}: induced-C4-free connected graphs={tot}, unsat={bad}; (n<=5 only) graphs with induced C4={c4}, of them sat={c4sat}')
