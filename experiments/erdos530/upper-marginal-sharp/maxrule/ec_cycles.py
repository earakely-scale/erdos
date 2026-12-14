#!/usr/bin/env python3
"""Edge-consistent maximum rules on cycles C_n and on random graphs without even holes (n = 7)."""
import itertools, random
from ec_sat import solve, connected
for n in range(3, 10):
    E = [(i, (i + 1) % n) for i in range(n)]
    print(f'C{n}: edge-consistent maximum rule exists = {solve(n, E)}', flush=True)

def even_hole(n, E):
    S = set(map(frozenset, E))
    adj = {v: {u for u in range(n) if frozenset((u, v)) in S} for v in range(n)}
    for k in (4, 6):
        for sub in itertools.combinations(range(n), k):
            if all(len(adj[v] & set(sub)) == 2 for v in sub):
                # 2-regular induced subgraph on k vertices: a hole iff connected (else two triangles for k=6)
                seen = {sub[0]}; st = [sub[0]]
                while st:
                    x = st.pop()
                    for y in adj[x] & set(sub):
                        if y not in seen: seen.add(y); st.append(y)
                if len(seen) == k: return True
    return False

rng = random.Random(5); tot = bad = 0
while tot < 60:
    n = 7; p = rng.choice([0.3, 0.45, 0.6, 0.75])
    E = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < p]
    if not connected(n, E) or even_hole(n, E): continue
    tot += 1
    if not solve(n, E): bad += 1; print('UNSAT even-hole-free', E, flush=True)
print(f'n=7 random connected even-hole-free graphs: {tot}, without edge-consistent maximum rule: {bad}')
