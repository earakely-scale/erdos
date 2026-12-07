"""Float probe of the best constant in upper-deletion-sharper/NOTES.md §4, (9)-(10).

FLOAT EVIDENCE ONLY, NOT A CERTIFICATE.  For the two-tent kernel of §4 on n+1 nodes,
w_d = [(72-|d|)_+ + 1728*1{d=0}]/576 and G_jk = w_{j-k}, the best constant in (9) at slope s and
centre i is

    C(s, i, n) = n/12 - max_{v >= 0} (2 v.b - v^T G v),   b_j = 1 - (s/2) w_{j-i},

i.e. the largest C such that (9), with 2 + 1/50 replaced by C, holds at centre i on the grid
(R = n/12; mass vector v >= 0 on the nodes, E_W = v^T G v, int W(y-z) dmu = sum_j w_{j-i} v_j, so
C = n/12 + min_v (v^T G v - 2 v.b)).  (9) at s = 25/2 needs C >= 2 + 1/50.  For any charges c >= 0
with Gc >= b as in (10), max_v (2 v.b - v^T G v) <= c^T G c, so no certificate of the form (10)
gives a larger constant than C(s, i, n).  The max is a concave QP over v >= 0, solved with
L-BFGS-B (float; a slightly suboptimal solve overestimates C).

Usage:
  python3 -B slope_probe.py table N   C(s, i, N) for s = 12.5 .. 3 at centres 0, 36, 72, 144, N/2
  python3 -B slope_probe.py scan N    end (i = 0) and middle (i = N/2) constants and 2s/C, s = 9 .. 24
  python3 -B slope_probe.py edge N    C and 2s/C at centres i = 0 .. 72 nodes (0 .. 6 grid units) from an end
"""
import sys

import numpy as np
from scipy.optimize import minimize


def wvec(n):
    d = np.arange(-n, n + 1)
    return (np.maximum(72 - np.abs(d), 0) + 1728 * (d == 0)) / 576.0


def f(s, i, n):
    w = wvec(n)
    idx = np.arange(n + 1)
    G = w[(idx[:, None] - idx[None, :]) + n]
    b = 1 - (s / 2) * w[(idx - i) + n]

    def obj(x):
        return -(2 * x @ b - x @ G @ x), -(2 * b - 2 * G @ x)

    r = minimize(obj, np.full(n + 1, 1 / 12), jac=True, method='L-BFGS-B',
                 bounds=[(0, None)] * (n + 1),
                 options={'maxiter': 5000, 'ftol': 1e-15, 'gtol': 1e-12})
    return n / 12 + r.fun


def table(n):
    for s in [12.5, 10, 8, 6, 5, 4, 3]:
        vals = [(f(s, i, n), i) for i in (0, 36, 72, 144, n // 2)]
        print(f"s={s:5}: " + "  ".join(f"i={i}:{v:.4f}" for v, i in vals), flush=True)


def scan(n):
    for s in [9, 11, 12.5, 14, 16, 18, 20, 24]:
        c0 = f(s, 0, n)
        cm = f(s, n // 2, n)
        print(f"n={n} s={s:5}: C_end={c0:.4f} slope_end=2s/C={2 * s / c0 if c0 > 0 else float('inf'):.3f}"
              f"   C_mid={cm:.4f} slope_mid={2 * s / cm:.3f}", flush=True)


def edge(n):
    for s in [8, 11, 12.5]:
        row = []
        for i in (0, 3, 6, 12, 18, 24, 36, 48, 72):
            c = f(s, i, n)
            row.append(f"i={i}:{c:.4f}/{2 * s / c if c > 0 else float('inf'):.2f}")
        print(f"n={n} s={s:5} C/slope: " + "  ".join(row), flush=True)


if __name__ == "__main__":
    mode = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 480
    {"table": table, "scan": scan, "edge": edge}[mode](n)
