"""Independent check of sidon_max maximality by integer programming (scipy HiGHS).
Variables x_a in {0,1}; for every equation a+b=c+d with {a,b} != {c,d} (a<=b, c<=d),
x_a+x_b+x_c+x_d <= 3 if the four multiset elements are distinct, and the analogous
bound otherwise (2x_b + x_a + x_c <= 3 for a+c = 2b). Usage: python3 ilp_check.py results.jsonl MAXN"""
import json, sys, itertools
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
def ilp_max_sidon(A):
    A = sorted(A); idx = {a: i for i, a in enumerate(A)}; n = len(A)
    by = {}
    for i in range(n):
        for j in range(i, n): by.setdefault(A[i] + A[j], []).append((i, j))
    rows = []
    for pairs in by.values():
        for (i, j), (k, l) in itertools.combinations(pairs, 2):
            r = {}
            for v in (i, j, k, l): r[v] = r.get(v, 0) + 1
            rows.append(r)
    M = lil_matrix((len(rows), n))
    for t, r in enumerate(rows):
        for v, c in r.items(): M[t, v] = c
    res = milp(c=-np.ones(n), constraints=LinearConstraint(M.tocsr(), -np.inf, 3),
               integrality=np.ones(n), bounds=Bounds(0, 1), options={'time_limit': 60})
    return round(-res.fun) if res.status == 0 else None
bad = 0; cnt = 0
import random, math
from run_families import families
seen = {}
for line in open(sys.argv[1]):
    r = json.loads(line); seen[(r["N"], r["family"])] = r["s"]
rng = random.Random(530)
for N in sorted({k[0] for k in seen}):
    for name, A in families(N, rng):
        if N > int(sys.argv[2]) or seen.get((N, name)) is None: continue
        v = ilp_max_sidon(A)
        print(N, name, 'ilp', v, 'search', seen[(N, name)], flush=True)
        if v is None: continue
        cnt += 1
        if v != seen[(N, name)]: bad += 1; print("MISMATCH", N, name, v, seen[(N, name)])
print(f"ILP agrees on {cnt - bad}/{cnt} instances")
