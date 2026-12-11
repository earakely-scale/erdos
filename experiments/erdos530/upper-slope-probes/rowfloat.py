"""Float copy of upper-large-deficit/check.py (fixed rows only), for probing R < 25/2.

FLOAT EVIDENCE ONLY, NOT A CERTIFICATE.  Differences from the exact checker: numpy floats instead
of Fractions; midpoint sums on the mesh instead of the checker's rectangle (lower/upper) bounds and
2^-20 floors; lengths need not lie on the mesh.  The constants SMOOTH, HOST, VARIANCE_SLACK and
CUTOFF and the formulas for cost, the variance v and the surplus follow check.py and
upper-large-deficit/NOTES.md (1)-(3) and §3-§4.

A cell t = i/mesh corresponds to a point x with y_x = t/R, at distance t*tau*M from the left end
of [M]. By reflection it suffices to check t <= R/2. A positive t0 skips cells within t0*tau*M
of either end. The full float check uses t0 = 0.
"""
from typing import NamedTuple

import numpy as np

SMOOTH, HOST, VSLACK, CUTOFF = 1e-5, 1e14, 1e-3, 1e-4


def score(w):
    w = np.asarray(w, float)
    j = np.maximum(1, (1 + np.floor(np.sqrt(1 + 4 * w))) // 2)
    return j - 1 + w / j


class CellMargin(NamedTuple):
    surplus: float
    squared_margin: float

    @property
    def surplus_positive(self) -> bool:
        return bool(self.surplus > 0)


def margin(R, s, betas, lengths, weights, ramps, mesh=64, detail=False, t0=0.0):
    """Return the minimum optimizer objective, minimum surplus, and worst objective cell index.

    A cell with positive surplus uses the squared margin surplus^2 - (2 - tau + VSLACK)*v.
    A cell with surplus <= 0 fails positivity and uses the optimizer penalty -1e6*abs(surplus).
    Among the saved kernels, normalized objectives below about -1 come from this penalty. A row
    passes when every surplus and squared margin is positive. With detail=True, a fourth return
    value maps each cell index to a CellMargin with its surplus and plain squared margin.
    The surplus_positive property tests the strict surplus condition on that cell.
    """
    lengths, weights = np.asarray(lengths, float), np.asarray(weights, float)
    betas = np.broadcast_to(np.asarray(betas, float), lengths.shape)
    ramps = np.asarray(ramps, float)
    tau = 1 / R
    H = lengths.max()
    if H > R or lengths.min() <= 0 or weights.min() <= 0 or betas.min() < 0 or ramps.min() < 0:
        if detail:
            raise ValueError("cell diagnostics require valid tent parameters")
        return -1e9, -1e9, 0
    agg = weights * (1 + betas)
    k_lo = 1 - tau
    k_hi = k_lo + 1 / HOST
    g_max = float(score(max(weights.sum(), (weights * betas).sum())))
    c0 = agg.sum(); c1 = (agg * lengths).sum()
    c2 = (agg * lengths**2 * (1 / 6 + (1 - ramps)**2 / 3)).sum()
    p_mass = (agg * ramps * lengths**2 / 3).sum()
    cost = (c1 * (1 - tau / 2) + k_hi**2 * c2) / s
    vf = 2 - tau + VSLACK
    p_zero = (agg * ramps * lengths / 2).sum()
    tv = 4 * g_max + 2 * p_zero / s
    ferr = tv * (2 * SMOOTH**2 + 3 * SMOOTH) + c0 / (2 * s * HOST)
    h, n = int(round(H * mesh)), int(round(R * mesh))
    z = (np.arange(h) + 0.5) / mesh  # midpoints
    tent = np.maximum(0, 1 - z[:, None] / lengths[None, :])
    plus = score(tent @ weights)
    minus = score(tent @ (weights * betas))
    # p on a long midpoint grid
    N = max(n, 2 * h) + 4
    zz = (np.arange(N) + 0.5) / mesh
    p = (agg * ramps * np.maximum(0, lengths[None, :] - zz[:, None])**2 / (2 * lengths[None, :])).sum(1)
    dz = 1 / mesh
    # P2 <= 2 int_0^H p^2 + p(v)p(R-v)
    pR = np.interp(R - z, zz, p, left=p[0], right=0)
    p_sq = 2 * dz * (p[:h] * (p[:h] + pR)).sum()
    plus_c = np.concatenate([[0], np.cumsum(plus)]) * dz
    minus_c = np.concatenate([[0], np.cumsum(minus)]) * dz
    plus2 = np.concatenate([[0], np.cumsum(plus**2)]) * dz
    minus2 = np.concatenate([[0], np.cumsum(minus**2)]) * dz
    worst = (np.inf, None); wsur = np.inf
    cells = {}
    pn = lambda u: np.interp(u, zz, p, left=0, right=0) + np.interp(R - u, zz, p, left=0, right=0)
    for i in range(int(round(t0 * mesh)), n // 2 + 1):
        t = i / mesh
        a = min(h, n - i); b = min(h, i)
        I = plus_c[a] + minus_c[b]
        I2 = plus2[a] + minus2[b]
        J = dz * ((plus[:a] * pn(t + z[:a])).sum() + (minus[:b] * pn(t - z[:b])).sum())
        v = I2 + k_hi**2 * p_sq / s**2 - 2 * k_lo * J / s
        v -= tau * (I - k_lo * p_mass / s)**2
        sur = k_lo * I - cost - s - CUTOFF * g_max - ferr
        positive = sur > 0
        squared_margin = sur**2 - vf * v if positive or detail else None
        m = squared_margin if positive else -abs(sur) * 1e6
        if detail:
            cells[i] = CellMargin(sur, squared_margin)
        wsur = min(wsur, sur)
        if m < worst[0]:
            worst = (m, i)
    result = (worst[0], wsur, worst[1])
    return (*result, cells) if detail else result


if __name__ == "__main__":
    # reproduce the published 25/2 and 13 rows of upper-large-deficit/check.py (float, t0 = 0)
    rows = [("25/2", 12.5, 2400, [.0026, .00001, .464, 48.3, .0471], [12.5, 12.5, 2.317, 7.007, 1.465],
             [2992, 128098, 292.2, 1222.1, 55380], [.9752, .9755, .7622, .9146, .8051]),
            ("13", 13, 720, [.0026, .00001, .464, 47.2, .0471], [13, 13, 2.41, 7.28, 1.53],
             [269, 10978, 26.3, 107.7, 4993], [.975, .976, .762, .916, .806])]
    ok = True
    for name, R, s, b, l, w, a in rows:
        for mesh in (32, 128):
            m, sur, cell = margin(R, s, b, l, w, a, mesh=mesh)
            print(f"{name} row, mesh {mesh}: margin {m:.6g}  score margin/s^2 {m / s**2:.6g}  "
                  f"min surplus {sur:.6g}  worst cell t={cell / mesh}")
            ok &= m > 0
    print("both published rows have positive float margin:", ok)
