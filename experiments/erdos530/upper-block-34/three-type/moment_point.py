"""Find a rational feasible point of the degree-four moment problem of NOTES.md §4 and store it.

The measure is supported on finitely many orbits with rational data, so that every moment is rational:
  type "N" (alpha != 0): the four points (r, e(u + iv), -2eu), (r, e(u - iv), -2eu), e = +-1,
                         with r = sqrt(3 - 5u^2 - v^2) > 0, each carrying a quarter of the orbit weight;
  type "Z" (alpha = 0):  the two points (0, sqrt(3c), sqrt(3(1-c)) e^{-+ i theta}), cos(theta) = t,
                         with s = sqrt(c(1-c)) rational, each carrying half of the orbit weight.
A floating-point LP (HiGHS) selects a support; the weights are then recomputed exactly over Q
(Gaussian elimination) and written to moment_point.json.  verify_moment_point.py checks the file
without this script and without scipy.

usage: moment_point.py [out.json]      (deterministic; no random numbers)"""
import json, sys
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_moment_point import EQUALITIES, LOWER, orbit_moments

orbits = []
for i in range(0, 16):                      # u = i/20, 5u^2 < 3
    for j in range(0, 35):                  # v = j/20, v^2 < 3
        u, v = Q(i, 20), Q(j, 20)
        if 3 - 5 * u * u - v * v > 0:
            orbits.append({"type": "N", "u": u, "v": v})
for p, q in [(0, 1), (1, 4), (1, 3), (1, 2), (2, 3), (3, 4), (1, 1), (4, 3), (3, 2), (2, 1), (3, 1), (4, 1), (1, 0)]:
    c, s = Q(p * p, p * p + q * q), Q(p * q, p * p + q * q)
    for t in [Q(k, 8) for k in range(-8, 9)]:
        orbits.append({"type": "Z", "c": c, "s": s, "t": t})

names = [n for n, _ in EQUALITIES] + [n for n, _ in LOWER]
M = [orbit_moments(o) for o in orbits]
Aeq = [[float(m[n]) for m in M] for n, _ in EQUALITIES]
beq = [float(b) for _, b in EQUALITIES]
Aub = [[-float(m[n]) for m in M] for n, _ in LOWER]
bub = [-float(b) for _, b in LOWER]
zmass = np.array([1.0 if o["type"] == "Z" else 0.0 for o in orbits])
res = linprog(zmass, A_ub=np.array(Aub), b_ub=np.array(bub), A_eq=np.array(Aeq), b_eq=np.array(beq),
              bounds=(0, None), method="highs-ds")
print("LP status", res.status, "orbits", len(orbits), "least mass on {alpha = 0} on this support grid: %.6f" % res.fun)
assert res.status == 0
support = [k for k in range(len(orbits)) if res.x[k] > 1e-9]

# exact weights on the support: solve the equalities over Q, free variables pinned to rounded LP values
rows = [[M[k][n] for k in support] + [b] for n, b in EQUALITIES]
ncol = len(support)
pivots, r = [], 0
for col in range(ncol):
    piv = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
    if piv is None:
        continue
    rows[r], rows[piv] = rows[piv], rows[r]
    rows[r] = [x / rows[r][col] for x in rows[r]]
    for i in range(len(rows)):
        if i != r and rows[i][col] != 0:
            f = rows[i][col]
            rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
    pivots.append(col); r += 1
assert all(row[-1] == 0 for row in rows[r:]), "equalities inconsistent on the support"
w = [None] * ncol
for col in range(ncol):
    if col not in pivots:
        w[col] = Q(float(res.x[support[col]])).limit_denominator(10 ** 6)
for i, col in enumerate(pivots):
    w[col] = rows[i][-1] - sum(rows[i][c2] * w[c2] for c2 in range(ncol) if c2 not in pivots)
assert all(x > 0 for x in w), "exact weights not positive"

def enc(o, weight):
    d = {k: (str(val) if isinstance(val, Q) else val) for k, val in o.items()}
    d["weight"] = str(weight)
    return d
out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("moment_point.json")
out.write_text(json.dumps({"orbits": [enc(orbits[k], x) for k, x in zip(support, w)]}, indent=1) + "\n")
print("support", len(support), "orbits, pivots", len(pivots), "; wrote", out.name)
