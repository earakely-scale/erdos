"""Float probe (not a certificate): box witnesses for the two-tent inequality (10).

G = gamma B^T B + d I with gamma = 1/576, d = 3 and B the length-72 window matrix
(windows v = -71..n, window v covers nodes v..v+71).  For a window vector h the
case (n, i) holds when

    cost(h) = gamma |h|^2 + (1/d) sum_j (1 - gamma (B^T h)_j - Z_j)_+^2
            <= n/12 - 2 - 1/50,           Z_j = (25/4) w_{j-i}.

Run: python3 -B box_probe.py
"""

import sys

import numpy as np
from scipy.optimize import minimize

SPAN = 72
GAMMA = 1.0 / 576
D = 3.0
MARGIN = 1.0 / 50


def local_term(n, centres):
    """(25/4) w_{j-i}, minimised over a block of centres (farther endpoint)."""
    j = np.arange(n + 1)
    lo, hi = min(centres), max(centres)
    dist = np.maximum(abs(j - lo), abs(j - hi))
    return 25.0 / 4 * (np.maximum(SPAN - dist, 0) + 1728.0 * (dist == 0)) / 576


def bt(h, n):
    """(B^T h)_j = sum of h_v over v in [j-71, j]; h indexed v = -71..n."""
    p = np.concatenate([[0.0], np.cumsum(h)])
    j = np.arange(n + 1)
    # index of v in h is v + 71
    return p[j + SPAN] - p[j]


def b(r, n):
    """(B r)_v = sum of r_j over j in [v, v+71] intersect [0, n]."""
    p = np.concatenate([[0.0], np.cumsum(r)])
    v = np.arange(-SPAN + 1, n + 1)
    a = np.clip(v, 0, n + 1)
    e = np.clip(v + SPAN, 0, n + 1)
    return p[e] - p[a]


def cost(h, n, z):
    r = np.maximum(1 - GAMMA * bt(h, n) - z, 0)
    return GAMMA * h @ h + (r @ r) / D


def grad(h, n, z):
    r = np.maximum(1 - GAMMA * bt(h, n) - z, 0)
    return 2 * GAMMA * h - (2 * GAMMA / D) * b(r, n)


def optimise(n, z, h0=None, mask=None, fixed=None):
    """Minimise cost; entries with mask False are held at `fixed`."""
    nv = n + SPAN
    if h0 is None:
        h0 = np.full(nv, 6.0)
    if mask is None:
        mask = np.ones(nv, bool)
    base = h0.copy() if fixed is None else fixed.copy()

    def f(x):
        h = base.copy()
        h[mask] = x
        return cost(h, n, z), grad(h, n, z)[mask]

    res = minimize(f, h0[mask], jac=True, method="L-BFGS-B",
                   options={"maxiter": 20000, "maxcor": 30, "ftol": 1e-15, "gtol": 1e-12})
    h = base.copy()
    h[mask] = res.x
    return h, res.fun


def slack(n, c):
    return n / 12 - 2 - MARGIN - c


def main():
    np.set_printoptions(precision=3, linewidth=150)
    n, i = 1440, 720
    z = local_term(n, [i])
    h, c = optimise(n, z)
    print(f"(n,i)=({n},{i}) optimal box cost slack {slack(n, c):.5f}")
    dev = np.abs(h - 6)
    v = np.arange(-SPAN + 1, n + 1)
    for thr in (1e-1, 1e-2, 1e-3, 1e-4):
        idx = v[dev > thr]
        left = idx[idx < i - 200].max() if np.any(idx < i - 200) else None
        cen = idx[(idx > i - 400) & (idx < i + 400)]
        print(f"  |h-6|>{thr:g}: left end support up to v={left}, centre support "
              f"[{cen.min()}, {cen.max()}] (centre {i})")
    print("  h near left end v=-71..:", h[:12], "...", h[60:84])
    print("  h near centre:", h[i + SPAN - 1 - 8 : i + SPAN - 1 + 9])


if __name__ == "__main__":
    sys.exit(main())
