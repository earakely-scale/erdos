"""Exact finite thresholds for the R=32 Sidon cover. Run with python3 -B."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
SCALE = 1 << 384
R = 32
KAPPA = Q(31, 32)
S = Q(9749, 1000)
BETA = Q(61, 200)  # upper bound for the tested outsider fraction
C = Q(13, 1000)
W0 = Q(17, 25 * 7) + Q(8 * 24, 25)
Z0 = W0 / 2 + C
GRID_MARGIN = Q(18, 1000)
MASS_LOSS = Q(1, 10**5)
INITIAL_HALF = 62
CUTOFF = Q(7, 25)
MISSED = Q(1, 1000)
OUTSIDE = 2 * Q(INITIAL_HALF, R) + MISSED
ROUNDING = Q(1, 2**74)


@dataclass(frozen=True)
class Cuts:
    degree: int
    triples: int
    quadruples: int
    heavy: Q


@dataclass(frozen=True)
class Row:
    name: str
    denominator: int
    passes: tuple[Cuts, Cuts, Cuts]
    tilt: Q
    original_width: bool


ROWS = (
    Row("117/118", 118, (
        Cuts(11_217_000, 7355 * 10**11, 4823 * 10**19, Q("23.65")),
        Cuts(3_272_000, 7310 * 10**10, 1633 * 10**18, Q("20.56")),
        Cuts(147_900, 2306 * 10**8, 3594 * 10**14, Q(24)),
    ), Q("1.067"), False),
    Row("117/118 at K=35/4", 118, (
        Cuts(14_852_000, 1288 * 10**12, 1117 * 10**20, Q("24.87")),
        Cuts(4_254_000, 1253 * 10**11, 3691 * 10**18, Q("27.33")),
        Cuts(69_940, 1456 * 10**8, 3030 * 10**14, Q(78)),
    ), Q("1.07126"), True),
    Row("102/103", 103, (
        Cuts(460_200_000, 1227 * 10**15, 3271 * 10**24, Q("43.10")),
        Cuts(142_400_000, 1307 * 10**14, 1200 * 10**23, Q("47.47")),
        Cuts(3_847_000, 1057 * 10**11, 2902 * 10**18, Q("246.36")),
    ), Q("1.01421"), True),
)


def unit_log(x):
    """Bound log(x), 1 <= x <= 2, by the series in u=(x-1)/(x+1)."""
    assert 1 <= x <= 2
    if x == 1:
        return (Q(0), Q(0))
    u = (x - 1) / (x + 1)
    power_lo, power_hi = (u * SCALE).__floor__(), (u * SCALE).__ceil__()
    square_lo = power_lo**2 // SCALE
    square_hi = -(-power_hi**2 // SCALE)
    lower = upper = 0
    for j in range(128):
        lower += power_lo // (2 * j + 1)
        upper += -(-power_hi // (2 * j + 1))
        power_lo = power_lo * square_lo // SCALE
        power_hi = -(-power_hi * square_hi // SCALE)
    # 2*sum_{k>=128} u^{2k+1}/(2k+1) <= 3*u^257.
    return Q(2 * lower, SCALE), Q(2 * upper + 3 * power_hi, SCALE)


LOG2 = unit_log(Q(2))


@lru_cache(maxsize=64)
def log_bounds(x):
    """Outward rational bounds after reducing the argument to [1,2)."""
    assert x > 0
    e = x.numerator.bit_length() - x.denominator.bit_length()
    r = x / Q(2)**e
    if r < 1:
        r *= 2
        e -= 1
    lo, hi = unit_log(r)
    return lo + e * LOG2[e < 0], hi + e * LOG2[e >= 0]


def cube_root_floor(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def root_bounds(x, degree):
    """Enclose the positive square/cube root between adjacent dyadics."""
    assert x >= 0 and degree in (2, 3)
    scaled = x.numerator * SCALE**degree
    n = scaled // x.denominator
    k = isqrt(n) if degree == 2 else cube_root_floor(n)
    exact = k**degree * x.denominator == scaled
    return Q(k, SCALE), Q(k if exact else k + 1, SCALE)


def retention(row):
    return (KAPPA * row.denominator / (row.denominator - 1))**2


def certificate(row, N, upper):
    """Upper or lower bounds for the four residuals in Theorem 1."""
    q = retention(row)
    delta = 1 - q
    M = N * q.denominator // q.numerator
    # The real residuals decrease in m. Round m down for upper residuals.
    m = root_bounds(Q(M), 2)[not upper]
    assert m >= 10**14 * R**2 and 1 / m < ROUNDING
    root_m = root_bounds(m, 2)[not upper]

    def log(x):
        return log_bounds(x)[upper]

    p = root_bounds(Q("2.01") * R * log(4 * m / MISSED) / (CUTOFF * m), 3)[upper]
    assert p < Q(1, 1000) and Q("2.01") * (1 - Q(3, 1000)) >= 2
    assert m**2 > (4 * 10**6)**3
    fp = Q(97, 100) * p
    outer = fp * (1 + log(m / fp))  # increasing in fp for 0 < fp < m
    size_cost = log(2 * m**2) / m

    outsiders = OUTSIDE
    records = 0
    previous_output_cost = 0
    residuals = []
    # (tested outsiders / m, pool cap / m, shared-endpoint error coefficient)
    tests = ((Q(9, 8), Q("1.14"), 6), (Q(1, 2), Q(".51"), 6), (S / R, BETA, 2))
    for i, (cuts, (t, beta, shared)) in enumerate(zip(row.passes, tests, strict=True)):
        D, P, T, V = cuts.degree, 2 * cuts.degree, cuts.triples, cuts.quadruples
        assert D >= 3 and T > P and V > 2 * T
        insert = Q(D + P, T) + Q(3 * T + (P + 3) * (D + P), V)
        assert insert < 1
        before = (Q(1, D) + insert) / (1 - insert)
        after = (Q(1, D) + Q(P, T) + Q(2 * T + (P + 3) * P, V)) / (1 - insert)
        h = cuts.heavy
        theta = 2 * (beta * h / (h**2 - 2 * beta))**2
        next_outsiders = t + theta + ROUNDING
        initial_size = KAPPA + outsiders + ROUNDING
        f = before * outsiders - after * next_outsiders
        rho = f / initial_size
        assert 0 < rho < 1 and 0 < f <= before * outsiders < KAPPA
        ell_lo, ell_hi = log_bounds(1 / rho)
        # In (10), increasing the previous output increases the current input.
        assert rho + before * ell_lo > previous_output_cost
        previous_output_cost = after * ell_hi
        records += f * (1 + log(1 / rho))
        assert h**2 > 2 * beta and next_outsiders < min(beta, outsiders)
        # sqrt(2 beta) + beta sqrt(1+beta) <= shared.
        assert root_bounds(2 * beta, 2)[1] + beta * root_bounds(1 + beta, 2)[1] < shared
        discarded = ((4 * h * beta * D + shared) / root_m
                     + beta * (17 * D + 2 * V + 12 * T + 2) / m)
        missing_mass = max(Q(0), R * f - MASS_LOSS)
        if i == 0:
            residual = 2 + 1 / m + discarded - (KAPPA - f) * (t + KAPPA - f)
        elif i == 1:
            coarse_peak = Q(3, 32) + Q(1, 4)
            residual = ((2 + t) * missing_mass + R**2 * coarse_peak * (1 / m + discarded)
                        - Q(172, 1000))
        else:
            residual = ((2 + 2 * S / R) * missing_mass
                        + R**2 * (W0 / m + 2 * Z0 * discarded)
                        + 2 * C * R / m * (2 * S + R / m) - GRID_MARGIN)
        residuals.append(residual)
        outsiders = next_outsiders

    a = KAPPA + outsiders + ROUNDING
    assert 1 < a < Q("1.273730")
    if row.original_width:
        assert a < 1 + Q(35, 4 * R)

    S4 = Q(V, 4) + T
    w = (2 + root_bounds(1 + 8 * S4, 2)[upper] + 4 * S4) / m
    u = w / 2 + root_bounds(w + w**2 / 4, 2)[upper]
    alpha = 1 + u + f
    y = row.tilt
    A = delta + q * y
    B = delta**2 + (1 - delta**2) * y
    assert Q(1, 2) < q < 1 and y > 1 and A**2 > B > A
    # The size contribution dominates the record saving at the final output.
    assert log_bounds(B / A)[0] > previous_output_cost + after * log_bounds(A**2 / B)[1]
    rate = KAPPA * log_bounds(y)[not upper] - alpha * log(A**2 / B) - a * log(B / A)
    return (*residuals, outer + records + 4 * size_cost - rate)


def first_certified(row):
    lo, hi = 2**150, 2**230
    assert max(certificate(row, lo, False)) > 0
    assert max(certificate(row, hi, True)) < 0
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if max(certificate(row, mid, True)) < 0:
            hi = mid
        else:
            lo = mid
    assert max(certificate(row, lo, False)) > 0
    return hi


def check_geometry():
    outer = run_path(str(HERE.parent / "upper-large-deficit" / "check.py"))
    source = next(t for t in outer["TESTS"] if t.inverse_deficit == R)
    assert source.half_size == INITIAL_HALF
    outer["check"](source, cutoff=CUTOFF)

    grid = run_path(str(HERE.parent / "upper-new-cover" / "check.py"))
    row = next(t for t in grid["ROWS"] if t.R == R)
    assert (row.s, row.mesh, row.width_steps, row.beta, row.c) == (
        S, 24, 168, Q(8, 25), C)
    assert grid["MASS_ERROR"] == MASS_LOSS
    assert grid["COUNT_ERROR"] + Q(4, 1000) == GRID_MARGIN
    grid["check_cover"](row)
    check_coarse_grid(grid)


def check_coarse_grid(grid):
    """The two tents in the middle pass have an exact 33 by 33 Gram matrix."""
    import numpy as np
    from scipy.linalg import cho_factor, cho_solve, toeplitz

    x = np.arange(R + 1)
    kernel = [3 * max(8 - j, 0) + (64 if j == 0 else 0) for j in x.tolist()]
    weights = np.array(kernel) / 256
    factor = cho_factor(toeplitz(weights), lower=True)
    one = cho_solve(factor, np.ones(R + 1))
    tangent = cho_solve(factor, np.eye(R + 1)) - np.outer(one, one) / one.sum()
    scale = grid["SCALE"]
    mass = R - 1 - MASS_LOSS
    least = None
    for i in range(R // 2 + 1):
        a = grid["rounded_charges"](x, 8 * weights, i, factor, one, tangent, float(mass))
        ga = grid["tent_product"](a, 8, 3, 64)
        level = Q(min(8 * kernel[abs(j - i)] * scale + v for j, v in enumerate(ga)),
                  256 * scale)
        energy = Q(sum(b * v for b, v in zip(a, ga, strict=True)), 256 * scale**2)
        margin = 2 * mass * level - energy - R
        assert level > 0 and margin > Q(172, 1000)
        least = (margin, i) if least is None else min(least, (margin, i))
    print(f"Middle pass: 17 centres, least margin > 0.172 at node {least[1]}.")



def check_graph_moments():
    """Enumerate labelled graphs up to five vertices, including equality on matchings."""
    q, y = Q(7, 9), Q(9, 8)
    delta = 1 - q
    A, B = delta + q * y, delta**2 + (1 - delta**2) * y
    count = 0
    for n in range(6):
        edges = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
        weights = [q**t.bit_count() * delta**(n - t.bit_count()) for t in range(1 << n)]
        for graph in range(1 << len(edges)):
            chosen = [e for i, e in enumerate(edges) if graph >> i & 1]
            alpha = [0] * (1 << n)
            for vertices in range(1, 1 << n):
                edge = next((e for e in chosen if e & vertices == e), None)
                if edge is None:
                    alpha[vertices] = vertices.bit_count()
                else:
                    bit = edge & -edge
                    alpha[vertices] = max(alpha[vertices ^ bit], alpha[vertices ^ (edge ^ bit)])
            lhs = sum(p * y**k for p, k in zip(weights, alpha, strict=True))
            k = alpha[-1]
            rhs = A**(2 * k - n) * B**(n - k)
            assert lhs <= rhs
            if all(i & j == 0 for i, j in combinations(chosen, 2)):
                assert lhs == rhs
            count += 1
    print(f"Graph moment test passed on {count} labelled graphs.")


if __name__ == "__main__":
    check_geometry()
    check_graph_moments()
    for row in ROWS:
        first = first_certified(row)
        power = (first - 1).bit_length()
        equations = (6, 7, 8, 11)
        failures = [eq for eq, lower in zip(equations, certificate(row, first - 1, False))
                    if lower > 0]
        dyadic = [(-r * 10**9).__floor__() for r in certificate(row, 2**power, True)]
        print(f"{row.name}: N0 = {first} <= 2^{power}. "
              f"Predecessor fails {failures}. Dyadic margins in units of 1e-9 >= {dyadic}.",
              flush=True)
