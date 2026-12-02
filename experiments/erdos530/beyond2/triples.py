"""Exact collision probabilities for a primitive integer triple (0, p, q)."""

from fractions import Fraction as F
from itertools import combinations
from math import gcd


def centered(x):
    return (x + F(1, 2)) % 1 - F(1, 2)


def collision(p, q, m):
    """Integrate conditional phase length by exact midpoint quadrature."""
    if not (0 < p < q and m >= 1):
        raise ValueError("expected 0 < p < q and m >= 1")
    g = gcd(p, q)
    p, q = p // g, q // g
    h = F(1, 2 * m)
    cuts = {F(0), F(1)}
    for d in (p, q, q - p):
        for shift in (0, h, 1 - h, F(1, 2)):
            cuts.update((k + shift) / F(d) for k in range(d))
    cuts = sorted(cuts)
    integral = F(0)
    for left, right in zip(cuts, cuts[1:]):
        mid = (left + right) / 2
        residues = (0, centered(p * mid), centered(q * mid))
        span = max(residues) - min(residues)
        integral += (right - left) * max(0, h - span)
    return m * integral


def occupied_exact(points, m):
    """Integrate the circular-gap expression for small integer sets."""
    h = F(1, 2 * m)
    cuts = {F(0), F(1)}
    differences = {b - a for a, b in combinations(sorted(points), 2)}
    for d in differences:
        for shift in (0, h, 1 - h):
            cuts.update((k + shift) / F(d) for k in range(d))
    cuts = sorted(cuts)
    integral = F(0)
    for left, right in zip(cuts, cuts[1:]):
        mid = (left + right) / 2
        angles = sorted(a * mid % 1 for a in points)
        gaps = [b - a for a, b in zip(angles, angles[1:])]
        gaps.append(1 + angles[0] - angles[-1])
        integral += (right - left) * sum(min(h, gap) for gap in gaps)
    return m * integral


def check():
    for q in range(2, 17):
        for p in range(1, q):
            if gcd(p, q) != 1:
                continue
            for m in (1, 2, 3, 5, 9, 16):
                value = collision(p, q, m)
                independent = F(1, 8 * m * m)
                assert abs(value - independent) <= min(F(1, 4 * m * q), F(1, 2 * q * q))
                assert value == collision(q - p, q, m)
                assert occupied_exact([0, p, q], m) == F(3, 2) - F(3, 4 * m) + value
                if m == 1:
                    assert value == F(1, 8)
                if p + q <= 2 * m or 2 * q - p <= 2 * m:
                    assert value == F(1, 4 * m * q)
    assert collision(6, 14, 3) == F(13, 1008)
    print("Exact checks passed. Table entries are m times the collision probability.")
    for p, q in ((1, 2), (1, 3), (2, 5), (3, 7), (9, 17), (34, 89), (137, 373)):
        print((p, q), *(str(m * collision(p, q, m)) for m in (1, 3, 5, 20)))


if __name__ == "__main__":
    check()
