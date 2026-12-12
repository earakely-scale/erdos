"""Float (exploration): the deletion program of upper-new-lever Proposition A1 once the
accepted joint counting inequality of upper-cap (Theorem 1, t-fc8fd03d69)

    x^2 + 2 x t <= 2 + C (1 - x)^2,   C = 3 + 2 sqrt 2,                  (1)

is added to the region.  (1) bounds t for every x > 0, so the cap points are no longer
a ray (k1, t >= 1) and Proposition A3 no longer applies in its ray form.

The region T' is: x <= 1; for t <= 1, x <= 1 - G(t) (G increasing); for t >= 1,
x <= 1 - G(1) (the b = 1 constraint, since b <= min(1, t)); and (1) everywhere.
For a retention q = 1 - delta, kappa(delta) is the least kappa with
q * max{x + delta t : (x, t) in T', x >= kappa} < kappa, and c^2 = min kappa^2 / q.

Rows:
  * proven: G(t) = t / s on [0, 1] ((TS) of upper-slope-floor 2.1, Lemma 1.1), plus (1).
    upper-cap's (2) is one feasible point of this program (kappa = 7687/10000, q = 103/150).
  * ideal per-centre route: G from the exact ceilings B(R) of exact_ceiling.py, linearly
    interpolated in R as in ceiling_limit.py, plus the counting curve on [4/5, 1], plus (1).
"""
import math
import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ceiling_limit as CL
LA = CL.LA

C = 3 + 2 * math.sqrt(2)
S = float(LA.S)
XS = np.linspace(0.70, 1.0, 30001)
TS = np.linspace(0.0, 1.0, 4001)


def H(x):
    return (2 + C * (1 - x) ** 2 - x * x) / (2 * x)


def tmax_table(G):
    gs = np.array([G(t) for t in TS])
    assert np.all(np.diff(gs) >= -1e-12), "G must be nondecreasing"
    out = np.empty_like(XS)
    for i, x in enumerate(XS):
        room = 1 - x
        if gs[-1] <= room:                      # every t <= 1, and every t >= 1, passes G
            tg = math.inf
        else:
            j = np.searchsorted(gs, room, side="right")
            tg = TS[j - 1] if j > 0 else -math.inf
        out[i] = min(tg, H(x)) if x > 0 else tg
    return out


def kappa_of(delta, tm):
    q = 1 - delta
    ok = tm >= 0
    vals = np.where(ok, XS + delta * np.maximum(tm, 0), -1.0)
    run = np.maximum.accumulate(vals[::-1])[::-1]   # run[i] = max over x >= XS[i]
    lo, hi = XS[0], 1.0
    for _ in range(60):
        k = (lo + hi) / 2
        i = np.searchsorted(XS, k, side="left")
        h = run[i] if i < len(XS) else -1.0
        if q * h < k:
            hi = k
        else:
            lo = k
    return hi


def best(G, deltas):
    tm = tmax_table(G)
    res = min(((kappa_of(d, tm) ** 2 / (1 - d)), d) for d in deltas)
    return math.sqrt(res[0]), res[1], kappa_of(res[1], tm)


def G_proven(t):
    return t / S


if __name__ == "__main__":
    deltas = np.linspace(0.10, 0.45, 3501)
    ks = (C + 2) / (C + 1 + math.sqrt(C + 3))
    print(f"(1) alone: cap x <= {ks:.6f} for t >= 1; ray-form A3 floor sqrt = {math.sqrt(ks):.6f}")
    c, d, k = best(G_proven, deltas)
    print(f"proven region (TS at s = {S:.5f}) + (1): c = {c:.6f} at delta {d:.4f}, kappa {k:.5f}"
          f"  (upper-cap (2): {0.7687 * math.sqrt(150 / 103):.6f} at delta {47/150:.4f})")
    c, d, k = best(CL.G_ceiling, deltas)
    print(f"ideal per-centre route (ceilings B(R)) + (1): c = {c:.6f} at delta {d:.4f}, kappa {k:.5f}")
    for sl in (6.0, 5.0, 4.0):
        c, d, k = best(lambda t, sl=sl: t / sl, deltas)
        print(f"  hypothetical global slope {sl} + (1): c = {c:.6f} at delta {d:.4f}")
