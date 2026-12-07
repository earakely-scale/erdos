"""Reproduce the five-tent squared margin on the original mesh of 1/512."""

import argparse
from fractions import Fraction as Q
from itertools import accumulate
from pathlib import Path
from runpy import run_path


PAPER = Path(__file__).resolve().parents[2] / "upper-large-deficit"


def product_coefficients(x, y):
    """All coefficients of the product, using one carry-free integer multiplication."""
    xmax, ymax = max(x), max(y)
    bound = max(xmax, ymax, min(len(x), len(y)) * xmax * ymax)
    stride = max(1, (bound.bit_length() + 7) // 8)

    def pack(values):
        return int.from_bytes(b"".join(v.to_bytes(stride, "little") for v in values), "little")

    length = len(x) + len(y) - 1
    product = (pack(x) * pack(y)).to_bytes(length * stride, "little")
    return [int.from_bytes(product[k:k + stride], "little")
            for k in range(0, len(product), stride)]


def cross_sums(plus, minus, p):
    """Lower rectangles for J at every centre cell, in units of 1/(mesh·scale²)."""
    n = len(p) - 1
    # The witness coordinate ranges from m to m+2 grid steps as both the
    # centre and the distance move across a cell. Both boundary ramps enter.
    ramp = [p[m + 2] + p[n - m] for m in range(n - 1)]
    right = product_coefficients(plus[1:n], ramp[::-1])
    left = product_coefficients([0] + minus[1:n], ramp)
    return [right[n - 2 - i] + left[i] for i in range(n // 2)]


def rectangles(g):
    lo = list(accumulate(g[1:], initial=0))
    hi = list(accumulate((z + 1 for z in g[:-1]), initial=0))
    sq = list(accumulate(((z + 1)**2 for z in g[:-1]), initial=0))
    return lo, hi, sq


def check(direct=False):
    # Read the accepted row parameters and pointwise rational functions.
    # The rectangle aggregation and the margin computation below are local.
    source = run_path(str(PAPER / "verify_independent.py"))
    test, = [t for t in source["TESTS"] if Q(t.inverse_deficit) == Q(25, 2)]
    row = source["Row"](test)
    mesh, scale = test.mesh, 2**20
    n = int(row.R * mesh)
    tau, s = row.tau, row.s
    if (mesh, n, s, row.uniform, row.H) != (512, 6400, 2400, False, row.R):
        raise ValueError("unexpected published row")
    host, eps = 10**14, Q(1, 10**5)
    k_lo, k_hi = 1 - tau, 1 - tau + Q(1, host)
    var_factor = 2 - tau + Q(1, 1000)
    c0 = sum(row.d)
    c1 = sum(c * h for c, h in zip(row.d, row.lam))
    c2 = sum(c * h**2 * (Q(1, 6) + (1 - a)**2 / 3)
             for c, h, a in zip(row.d, row.lam, row.a))
    p_mass = sum(c * a * h**2 / 3 for c, h, a in zip(row.d, row.lam, row.a))
    peak = max(row.g(Q(0), side) for side in (True, False))
    error = (4 * peak + 2 * row.p(Q(0)) / s) * (2 * eps**2 + 3 * eps) + c0 / (2 * s * host)
    cost = ((1 - tau / 2) * c1 + k_hi**2 * c2) / s

    grid = [Q(j, mesh) for j in range(n + 1)]
    plus, minus = ([int(scale * row.g(u, side)) for u in grid] for side in (False, True))
    p = [int(scale * row.p(u)) for u in grid]
    products = cross_sums(plus, minus, p)
    if direct:
        # Evaluate the four products at the endpoints of the original rectangles.
        for i, cross in enumerate(products):
            right = sum(plus[j + 1] * (p[i + j + 2] + p[n - i - j]) for j in range(n - i - 1))
            left = sum(minus[j + 1] * (p[i + 1 - j] + p[n - i + j + 1]) for j in range(i))
            if cross != right + left:
                raise ValueError(f"packed and direct rectangles disagree at cell {i}")
    plo, phi, psq = rectangles(plus)
    mlo, mhi, msq = rectangles(minus)
    unit, sq_unit = mesh * scale, mesh * scale**2
    p2 = Q(2 * sum((p[j] + 1) * (p[j] + p[n - 1 - j] + 2) for j in range(n)), sq_unit)

    worst = None
    for i, cross in enumerate(products):
        ilo = Q(plo[n - i - 1] + mlo[i], unit)
        ihi = Q(phi[n - i] + mhi[i + 1], unit)
        i2 = Q(psq[n - i] + msq[i + 1], sq_unit)
        distance = max(0, ilo - k_hi * p_mass / s, k_lo * p_mass / s - ihi)
        variance = i2 + k_hi**2 * p2 / s**2 - 2 * k_lo * Q(cross, sq_unit) / s - tau * distance**2
        surplus = k_lo * ilo - cost - s - peak / 10000 - error
        margin = surplus**2 - var_factor * variance
        if surplus <= 0 or variance < 0 or margin <= 0:
            raise ValueError(f"published row fails at cell {i}")
        if worst is None or margin < worst[0]:
            worst = margin, i
    return len(products), worst


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--direct", action="store_true", help="also compare every J with its direct sum")
    args = parser.parse_args()
    cells, (margin, cell) = check(direct=args.direct)
    floor = (1000 * margin).__floor__()
    if (cells, floor, cell) != (3200, 8702905, 0):
        raise ValueError("published minimum differs from the reported margin or cell")
    print(f"R=25/2, s=2400, {cells} closed cells; squared margin >= {floor}/1000 at cell {cell}")
