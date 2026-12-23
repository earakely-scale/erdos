"""REACHDENSE7 §1: which mark pairs must be scanned at q=388961 (exact)."""
from itertools import combinations
from math import gcd
q = 388961; N = q * q - 1
y = [1, 120, 17402255676, 17402255677, 34804511099, 52206766487, 87011277249, 104413532642]
P = list(combinations(range(8), 2))
g = {p: gcd(y[p[1]] - y[p[0]], N) for p in P}
units = [p for p in P if g[p] == 1]
print("gcd(y_b-y_a, N):", g)
print("unit pairs:", units)
S4 = [s for s in combinations(range(8), 4) if not any(set(p) <= set(s) for p in units)]
print("4-subsets avoiding all unit pairs:", len(S4))
nonunit = [p for p in P if g[p] > 1]
hits = lambda C: all(any(set(p) <= set(s) for p in C) for s in S4)
for r in (1, 2, 3):
    assert not any(hits(C) for C in combinations(nonunit, r)), r
print("no set of <=3 non-unit pairs meets all of them")
C = [(0, 4), (0, 5), (1, 2), (4, 5)]
assert hits(C)
print("cover", C, "with g =", [g[p] for p in C], "meets all", len(S4))
print("number of 4-pair covers:", sum(hits(C) for C in combinations(nonunit, 4)))
