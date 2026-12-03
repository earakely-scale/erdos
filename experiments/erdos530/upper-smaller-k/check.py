"""Verify the rational certificates in NOTES.md (Python 3.10+, NumPy, SciPy).

The linear solver proposes grid charges. All proof inequalities, including
the matrix products for the rounded charges, use Python integers or Fraction.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import isqrt, lcm

import numpy as np
from scipy.linalg import cho_factor, cho_solve, toeplitz


@dataclass(frozen=True)
class Row:
    R: int
    s: Q
    cut: int
    forward: str
    reverse: str
    beta: int
    mesh: int
    coefficient: Q
    saving_denominator: int


ROWS = (
    Row(100, Q("38.49"), 15, ".75 9.5 11.75 29 32.5 36.25 8",
        "0 0 4 2.75 7.5 22.5 4.25", 326, 30, Q("37.5"), 511),
    Row(135, Q("36.89"), 19, "1.34 6.71 12.7 23.37 29.61 31.75 7.09",
        "0 .02 3.48 1.69 7.19 24.2 3.76", 298, 28, Q("35.9"), 428),
)
LENGTHS = (48, 24, 12, 6, 3, Q(3, 2), Q(1, 2))
FORWARD_SHARE = Q(13, 25)
SCALE = 2**20
HOST = 10**14
CUTOFF = Q(1, 10000)


def score(weight):
    """Compute the lower envelope of j-1+weight/j over positive integers."""
    j = max(1, (1 + isqrt(1 + 4 * weight.numerator // weight.denominator)) // 2)
    assert j * (j - 1) <= weight <= j * (j + 1)
    return j - 1 + weight / j


def scores(s, lengths, heights, extra_height, count):
    """Return floors of SCALE*s*g at all integral mesh distances."""
    values = []
    for j in range(count):
        weight = sum(c * Q(max(0, width - j), width)
                     for width, c in zip(lengths, heights, strict=True))
        if j == 0:
            weight += extra_height
        values.append((SCALE * s * score(weight)).__floor__())
    return values


def tent_product(charges, lengths, slopes, diagonal):
    """Apply the integer tent matrix using its centered second differences.

    The second difference of (d-|j|)_+ is +1 at -d,d and -2 at zero.
    The two initial values are the convolution at rows -1 and 0.
    """
    count = len(charges)
    previous = sum(slope * sum((d - j - 1) * a for j, a in enumerate(charges[:d-1]))
                   for d, slope in zip(lengths, slopes, strict=True))
    current = sum(slope * sum((d - j) * a for j, a in enumerate(charges[:d]))
                  for d, slope in zip(lengths, slopes, strict=True))
    center = -2 * sum(slopes)
    differences = [center * a for a in charges]
    for d, slope in zip(lengths, slopes, strict=True):
        for j in range(count - d):
            differences[j] += slope * charges[j + d]
            differences[j + d] += slope * charges[j]
    product = []
    for a, change in zip(charges, differences, strict=True):
        product.append(current + diagonal * a)
        previous, current = current, 2 * current - previous + change
    return product


def node_bounds(row, i, plus, minus):
    """Integer lower ordinates for the center cell ending at i/mesh."""
    denominator = (row.R - 2 * row.cut) * row.mesh

    def cdf(j):
        return min(denominator, max(0, j - row.cut * row.mesh))

    low, high = cdf(i - 1), cdf(i)
    result = []
    for j in range(len(plus)):
        p, m = plus[abs(i - j)], minus[abs(i - j)]
        right = ((2 * denominator - high - cdf(j + 1)) * p + 2 * low * m) // (2 * denominator)
        left = ((low + cdf(j - 2)) * p + 2 * (denominator - high) * m) // (2 * denominator)
        if j == i:
            result.append(min(left, right))
        else:
            result.append(right if j > i else left)
    return result


def check_cover(row):
    R, s, q = row.R, row.s, row.mesh
    assert 0 < 2 * row.cut < R and R * q % 2 == 0 and s > 0
    forward = tuple(map(Q, row.forward.split()))
    reverse = tuple(map(Q, row.reverse.split()))
    assert min(forward + reverse) >= 0 and row.beta > 0
    assert all(int(width * q) == width * q for width in LENGTHS)
    lengths = [int(width * q) for width in LENGTHS]
    count = R * q + 2
    assert max(lengths) < count
    heights = [a + b for a, b in zip(forward, reverse, strict=True)]
    denominator = lcm(*lengths) * lcm(*(w.denominator for w in heights))
    slopes = [int(Q(denominator, d) * w) for d, w in zip(lengths, heights, strict=True)]
    assert all(slope * d == denominator * w
               for slope, d, w in zip(slopes, lengths, heights, strict=True))
    diagonal = denominator * row.beta * q
    column = [sum(slope * max(0, d - j) for slope, d in zip(slopes, lengths, strict=True))
              for j in range(count)]
    column[0] += diagonal
    integral = sum(w * width for w, width in zip(heights, LENGTHS, strict=True)) + row.beta
    extra = row.beta * q
    plus = scores(s, lengths, forward, extra * FORWARD_SHARE, count)
    minus = scores(s, lengths, reverse, extra * (1 - FORWARD_SHARE), count)
    gmax = score(max(sum(forward) + extra * FORWARD_SHARE,
                     sum(reverse) + extra * (1 - FORWARD_SHARE)))

    # Minimize the grid quadratic with mass R-1, successively setting
    # negative coordinates to zero. The matrix below gives the charge
    # changes preserving total mass. These choices only propose witnesses.
    factor = cho_factor(toeplitz(np.array(column, dtype=float) / denominator), lower=True)
    one = cho_solve(factor, np.ones(count))
    tangent = cho_solve(factor, np.eye(count))
    tangent -= np.outer(one, one) / one.sum()
    minimum_margin = None
    cells = R * q // 2 + 1
    for first in range(0, cells, 32):
        indices = np.arange(first, min(first + 32, cells))
        ordinates = [node_bounds(row, int(i), plus, minus) for i in indices]
        z = np.array(ordinates, dtype=float).T / SCALE
        kz = cho_solve(factor, z)
        levels = (R - 1 + kz.sum(axis=0)) / one.sum()
        candidates = np.outer(one, levels) - kz
        for i, bounds, initial in zip(indices, ordinates, candidates.T, strict=True):
            a = initial
            active = np.flatnonzero(a < -1e-9)
            for _ in range(6):
                if not active.size:
                    break
                adjustment = np.linalg.solve(tangent[np.ix_(active, active)], initial[active])
                a = initial - tangent[:, active] @ adjustment
                negative = np.flatnonzero(a < -1e-8)
                if not negative.size:
                    break
                active = np.union1d(active, negative)

            # From this line to the final assertion the candidate is treated
            # as arbitrary input and every operation is exact.
            charges = [round(float(value) * SCALE) for value in a]
            product = tent_product(charges, lengths, slopes, diagonal)
            level = Q(min(v + denominator * z0 for v, z0 in zip(product, bounds, strict=True)),
                      denominator * SCALE)
            assert level > 0
            energy = Q(sum(v * b for v, b in zip(charges, product, strict=True)), denominator * SCALE**2)
            error = Q(column[0], denominator * HOST)
            margin = (2 * (R - 1) * level - energy - R * integral - error) / (2 * s) - s - CUTOFF * gmax
            if minimum_margin is None or margin < minimum_margin[0]:
                minimum_margin = (margin, int(i))

    margin, cell = minimum_margin
    print(f"R={R}, s={s}, {cells} cells, least surplus >= "
          f"{(1000 * margin).__floor__()}/1000 at cell {cell}", flush=True)
    assert margin > 0


def check_deletion(row):
    sigma = Q(1, row.R)
    coefficient = row.coefficient
    assert row.s - 1 + sigma / HOST < coefficient
    gap, tail, slack = Q(3, 100000), Q(1, 50000), Q(1, 10**8)
    delta = (sigma + gap) / (1 - coefficient * sigma)
    keep = 1 - delta - slack
    saving = Q(1, row.saving_denominator)
    m0, n0 = 2**181, 2**362
    assert 1 + coefficient * sigma < 2 and m0 * sigma**2 >= HOST
    assert 0 < delta < Q(1, 2) and Q(1, 2) < keep < 1
    assert delta - sigma - coefficient * sigma * delta == gap

    log2_upper = Q(7, 10)
    assert 1 + log2_upper + log2_upper**2/2 + log2_upper**3/6 > 2
    assert 362 * log2_upper < 256 and Q(3240000) / sigma < (2**11)**3
    assert 256**4 < (2**11)**3 and (2**60)**3 < m0
    cover_count = Q(2 * 2**11 * 2**11, 2**60) + Q(256, m0)
    assert Q(19, 16)**4 < 2 and 2 * (2**45)**4 == m0
    graph_count = 96 * 181 * log2_upper * Q(16, 19 * 2**45)
    assert Q(3, 2)**8 < 2**5 and (2**22)**8 * 2**5 == m0
    finite_error = Q(104, 3 * 2**22) + Q(64, 2**45)
    assert finite_error + tail < gap
    assert cover_count + graph_count < tail**2 - Q(1, 10**11)
    assert Q(m0, 10**11) > 2
    assert slack * n0 >= 2 and slack**2 * n0 > 16
    assert (1 - sigma)**2 < (1 - saving)**2 * keep
    print(f"R={row.R}, N>=2^362, strict saving 1/{row.saving_denominator}")


def check_endpoint():
    s = Q(23, 2)
    p = Q(199, 99) / s
    bound = sum((1 - j * p)**2 / j for j in range(1, int(1 / p) + 1))
    assert bound == Q(34347097, 34564860) < 1
    print(f"Endpoint relaxation at s={s}: H={bound}")


def check_finite_counts():
    host = range(1, 11)
    count = 0
    for size in range(1, 6):
        for seed in combinations(host, size):
            sums = [a + b for a, b in combinations_with_replacement(seed, 2)]
            if len(set(sums)) != len(sums):
                continue
            outsiders = sorted(set(host).difference(seed))
            for cut in range(11):
                for x, y in combinations(outsiders, 2):
                    charges = 0
                    for preferred_left in (False, True):
                        def displacements(v):
                            left = v <= cut
                            sign = 1 if left else -1
                            return {sign * (a - v) for a in seed
                                    if left == preferred_left or (a <= cut) == left}
                        charges += len(displacements(x) & displacements(y))
                    assert charges <= 2
                    count += 1

    # Compare the recurrence used for (6) to direct matrix multiplication.
    charges = [2, -4, 6, 0, 1, 3, -5, 7, -2]
    lengths, slopes, diagonal = [1, 3, 7], [4, 2, 5], 13
    for i, actual in enumerate(tent_product(charges, lengths, slopes, diagonal)):
        direct = sum(a * sum(w * max(0, d - abs(i - j)) for d, w in zip(lengths, slopes))
                     for j, a in enumerate(charges))
        assert actual == direct + diagonal * charges[i]
    print(f"Checked the two coin outcomes on {count} finite seed/cut/point-pair cases.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Certificate checks require Python assertions.")
    check_finite_counts()
    check_endpoint()
    for row in ROWS:
        check_cover(row)
        check_deletion(row)
