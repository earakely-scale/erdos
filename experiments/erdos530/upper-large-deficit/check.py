"""Exact rectangle bounds for the signed-difference tests in NOTES.md. Python 3.10+."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import accumulate
from math import isqrt


@dataclass(frozen=True)
class Test:
    inverse_deficit: int | str
    half_size: int
    reverse_weight: str
    lengths: str
    weights: str
    uniform: bool = False
    ramps: str = ".965 .94 .915 .905 .89"
    mesh: int = 64


TESTS = (
    Test(100, 48, ".062", "50 20 9.25 5.4 2.25", "4.8 10.6 21.5 24.5 45", True),
    Test(80, 50, ".058", "40 18.4 9.2 5.5 2.4", "7.4 10.7 21.1 22.5 42", True),
    *(Test(r, 49, ".077", "40 18 7 3.5 1.35", "5.9 14.6 23.5 24.4 41.8")
      for r in range(79, 53, -1)),
    *(Test(r, 49, ".087", "44 22.8 8.3 4.6 2", "3.8 14.5 24.4 27.1 48.1")
      for r in range(53, 49, -1)),
    Test(45, 51, ".114", "43 23.2 8.7 5.1 1.9", "5.1 13.7 22.6 25.9 45.9"),
    Test(40, 55, ".095", "40 24 10.3 5.5 2.25", "4.2 16.5 25.75 27.7 48.4"),
    Test(32, 62, ".134", "32 19.6 17 6.1 2.3", "13 3.8 24.8 41.3 66.3"),
    Test(25, 70, ".158", "25 25 13.7 5.75 2.55", "5.2 22 40.7 32.5 54.1"),
    Test(20, 105, ".18", "20 19.8 10.9 5.5 3.3", "30.6 71.2 91 100 74"),
    Test(18, 145, ".192", "18 11.4 9.55 4.4 2.75", "212 72 126.5 64.3 121"),
    Test(16, 250, ".193", "16 16 8.7 8.7 2.8", "151 566 318 364 390"),
    Test(15, 280, ".152 .081 .803 .597 .334", "15 15 7.26 7.44 2.16", "181 1040 385 292 503",
         ramps=".974 .983 .841 1.018 .772"),
    Test(14, 600, ".012 .0001 1 1 .455", "14 14 7.74 7.74 1.063", "391 5789 310 2553 3737",
         ramps=".978 .978 .923 .923 .805", mesh=128),
    Test(13, 720, ".0026 .00001 .464 47.2 .0471", "13 13 2.41 7.28 1.53",
         "269 10978 26.3 107.7 4993", ramps=".975 .976 .762 .916 .806", mesh=128),
    Test("25/2", 2400, ".0026 .00001 .464 48.3 .0471", "12.5 12.5 2.317 7.007 1.465",
         "2992 128098 292.2 1222.1 55380", ramps=".9752 .9755 .7622 .9146 .8051", mesh=512),
)
SMOOTH = Q(1, 10**5)
HOST = 10**14
VARIANCE_SLACK = Q(1, 1000)
CUTOFF = Q(1, 10000)
SCALE = 2**20


def score(w):
    # j(j-1) <= w <= j(j + 1)
    j = max(1, (1 + isqrt(1 + (4 * w.numerator) // w.denominator)) // 2)
    return j - 1 + w / j


def floor_scaled(x):
    return (x.numerator * SCALE) // x.denominator


def minimum_distance(lo, hi):
    """Distance from [lo, hi] to 0."""
    assert lo <= hi
    return max(0, lo, -hi)


def check(test, *, cutoff=CUTOFF):
    """Certify the row with the specified allowance for low-representation points."""
    R, s, mesh = Q(test.inverse_deficit), test.half_size, test.mesh
    tau = 1 / R
    lengths = list(map(Q, test.lengths.split()))
    weights = list(map(Q, test.weights.split()))
    H = max(lengths)
    betas = list(map(Q, test.reverse_weight.split()))
    if len(betas) == 1:
        betas *= len(lengths)
    ramps = list(map(Q, test.ramps.split()))
    windows = list(zip(lengths, weights, betas, ramps, strict=True))
    aggregate = [(length, c * (1 + b), a) for length, c, b, a in windows]
    assert min(lengths) > 0 and H <= R
    assert all(c > 0 and b >= 0 and a >= 0 for _, c, b, a in windows)
    if test.uniform:
        assert 2 * H <= R
    h, n = int(H * mesh), int(R * mesh)
    assert h == H * mesh and n == R * mesh and n % 2 == 0
    k_lo = 1 - tau
    k_hi = 1 if test.uniform else k_lo + Q(1, HOST)
    g_max = score(max(sum(weights), sum(c * b for _, c, b, _ in windows)))
    c0 = sum(c for _, c, _ in aggregate)
    c1 = sum(c * length for length, c, _ in aggregate)
    c2 = sum(
        c * length**2 * (Q(1, 6) + (1 - a)**2 / 3) for length, c, a in aggregate
    )
    p_mass = sum(c * a * length**2 / 3 for length, c, a in aggregate)
    cost = (c1 * (1 if test.uniform else 1 - tau / 2) + k_hi**2 * c2) / s
    variance_factor = (2 if test.uniform else 2 - tau) + VARIANCE_SLACK

    # Moving each atom by at most SMOOTH² * tau costs its test's total variation
    # times the maximum smoothed mass in an interval of twice this length.
    p_zero = sum(c * a * length / 2 for length, c, a in aggregate)
    total_variation = 4 * g_max + 2 * p_zero / s
    window_error = 1 / (HOST * SMOOTH**2)
    assert SMOOTH**2 + window_error + SMOOTH**2 * window_error < VARIANCE_SLACK
    assert 2 * (2 + VARIANCE_SLACK) <= 3**2
    finite_error = total_variation * (2 * SMOOTH**2 + 3 * SMOOTH) + c0 / (2 * s * HOST)

    # Each entry lies between its stored integer / SCALE and (integer + 1) / SCALE.
    plus, minus, p = [], [], []
    for j in range(h + 1):
        z = Q(j, mesh)
        w = sum(c * max(0, 1 - z / length) for length, c, _, _ in windows)
        back = sum(c * b * max(0, 1 - z / length) for length, c, b, _ in windows)
        ramp = sum(
            c * a * max(0, length - z)**2 / (2 * length) for length, c, a in aggregate
        )
        plus.append(floor_scaled(score(w)))
        minus.append(floor_scaled(score(back)))
        p.append(floor_scaled(ramp))
    # Beyond the support, zero is a lower bound and one fixed-point unit is an upper bound.
    p.extend([0] * (max(n, 2 * h) + 3))
    measure = mesh * SCALE
    square_measure = measure * SCALE

    def rectangles(curve):
        lower = list(accumulate(curve[1:], initial=0))
        upper = list(accumulate((v + 1 for v in curve[:-1]), initial=0))
        second = list(accumulate(((v + 1)**2 for v in curve[:-1]), initial=0))
        return lower, upper, second

    plus_lo, plus_hi, plus_sq = rectangles(plus)
    minus_lo, minus_hi, minus_sq = rectangles(minus)
    # 2 int p² + 2 int p(y)p(R-y). At greater inverse deficits the overlap decreases.
    p_square_sum = sum(
        (p[j] + 1) * ((p[j] + 1) + (p[n - j - 1] + 1)) for j in range(h)
    )
    p_sq = Q(2 * p_square_sum, square_measure)
    worst = None
    cells = h if test.uniform else n // 2
    for i in range(cells + int(test.uniform)):
        # Uniform rows have a separate last case x/tau >= H.
        far = test.uniform and i == h
        a_lo = h if test.uniform else min(h, n - i - 1)
        a_hi = h if test.uniform else min(h, n - i)
        b_lo, b_hi = min(h, i), min(h, i + 1)
        mass_lo = Q(plus_lo[a_lo] + minus_lo[b_lo], measure)
        mass_hi = Q(plus_hi[a_hi] + minus_hi[b_hi], measure)
        z_sq = Q(plus_sq[a_hi] + minus_sq[b_hi], square_measure)
        cross = 0
        if not far:
            cross = sum(plus[j + 1] * p[i + j + 2] for j in range(a_lo))
            cross += sum(minus[j + 1] * p[i + 1 - j] for j in range(b_lo))
            if not test.uniform:
                cross += sum(plus[j + 1] * p[n - i - j] for j in range(a_lo))
                cross += sum(minus[j + 1] * p[n - i + j + 1] for j in range(b_lo))
        v = z_sq + k_hi**2 * p_sq / s**2 - 2 * k_lo * Q(cross, square_measure) / s
        if not test.uniform:
            centered_mass = minimum_distance(
                mass_lo - k_hi * p_mass / s, mass_hi - k_lo * p_mass / s
            )
            v -= tau * centered_mass**2
        surplus = k_lo * mass_lo - cost - s - cutoff * g_max - finite_error
        assert surplus > 0 and v >= 0
        margin = surplus**2 - variance_factor * v
        if worst is None or margin < worst[0]:
            worst = (margin, i)
    margin, cell = worst
    assert margin > 0, (R, s, cell, margin)
    lower = (1000 * margin.numerator) // margin.denominator
    print(f"R={str(R):>4}  s={s:3d}  squared margin >= {lower}/1000  (cell {cell})")


def check_covering_ranges():
    """Extend each fixed-deficit certificate to the interval after the previous row."""
    coefficients = {}
    previous = None
    for test in TESTS:
        inverse = Q(test.inverse_deficit)
        if previous is not None:
            assert inverse < previous
        if test.uniform:
            coefficient = 2 * test.half_size
        else:
            coefficient = max(coefficients[previous], 2 * test.half_size * previous / inverse)
        coefficients[inverse] = coefficient
        previous = inverse
    for inverse, expected in [(100, 96), (50, 100), (25, Q(896, 5)), (Q(25, 2), 4992)]:
        assert coefficients[inverse] == expected
        print(f"All positive deficits up to {1 / Q(inverse)}: K <= {expected}")


if __name__ == "__main__":
    for test in TESTS:
        check(test)
    check_covering_ranges()
