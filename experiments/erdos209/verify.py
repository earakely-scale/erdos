"""Exact check of the four-line family for Erdos #209 (FC erdos_209), in Fractions.
Lines a: y = 0, b: x = 0, c: y = x (all through the origin) and d: through (1,2), (2,0).
Checks: no two parallel, no point on all four, and no Gallai triangle (three lines whose three
pairwise intersection points are distinct and each lie on exactly two of the four lines)."""
from fractions import Fraction as F
from itertools import combinations
# a line through p, q: the set of x with cross(p - x, q - x) = 0
L = {'a': ((0, 0), (1, 0)), 'b': ((0, 0), (0, 1)), 'c': ((0, 0), (1, 1)), 'd': ((1, 2), (2, 0))}
def direction(l): (p, q) = L[l]; return (q[0] - p[0], q[1] - p[1])
def on(x, l):
    (p, q) = L[l]
    return (p[0] - x[0]) * (q[1] - x[1]) - (q[0] - x[0]) * (p[1] - x[1]) == 0
def meet(l, m):  # unique intersection point of two non-parallel lines, by Cramer's rule
    (p, _), (r, _) = L[l], L[m]
    (u, v), (s, t) = direction(l), direction(m)
    det = u * (-t) - (-s) * v
    lam = F((r[0] - p[0]) * (-t) - (-s) * (r[1] - p[1]), det)
    return (p[0] + lam * u, p[1] + lam * v)
for l, m in combinations(L, 2):
    (u, v), (s, t) = direction(l), direction(m)
    assert u * t - s * v != 0, (l, m)          # not parallel
    x = meet(l, m); assert on(x, l) and on(x, m)
mult = {}
for l, m in combinations(L, 2):
    x = meet(l, m); mult[x] = sum(on(x, n) for n in L)
print({"(%s, %s)" % x: v for x, v in mult.items()})
assert max(mult.values()) == 3                 # the origin; no point on four lines
gallai = [t for t in combinations(L, 3)
          if len({meet(t[0], t[1]), meet(t[1], t[2]), meet(t[0], t[2])}) == 3
          and all(mult[meet(*e)] == 2 for e in combinations(t, 2))]
assert gallai == [], gallai
print("OK: 4 pairwise non-parallel lines, max multiplicity 3, no Gallai triangle")
