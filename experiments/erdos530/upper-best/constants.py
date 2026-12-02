"""Rational certificates for the Sidon container and deletion bounds in NOTE.md."""

from fractions import Fraction as Q
from itertools import pairwise
from math import isqrt


# (window length in units of U, coefficient, boundary-ramp factor)
WINDOWS = tuple((Q(length), Q(weight), Q(tilt)) for length, weight, tilt in (
    ("68.7", "4.57", ".965"), ("24.2", "13.76", ".94"),
    ("9.65", "25", ".915"), ("5.43", "27.56", ".905"),
    ("2.23", "48.4", ".89"),
))
NU = Q(1, 2**32)
TARGET = Q("65.604")
CUTOFF = Q(1, 70000)
BETA = Q(1, 2**20)
RATIO = Q(1045, 16)


def tent_sum(x, tents):
    return sum(c * max(0, 1 - x / length) for length, c in tents)


def primitive(x, tents):
    return sum(c * max(0, length - x)**2 / (2 * length) for length, c in tents)


def support_score(value):
    # j minimizes j-1+value/j between the breakpoints (j-1)j and j(j+1).
    j = max(1, (1 + isqrt(1 + (4 * value.numerator) // value.denominator)) // 2)
    return j - 1 + value / j


def kernel_moments(tents, ramps):
    knots = sorted({Q(0), *(length for length, _ in tents)})
    score_mean = score_square = primitive_square = Q(0)
    for left, right in pairwise(knots):
        width = right - left
        p0 = primitive(left, ramps)
        p1 = primitive((left + right) / 2, ramps)
        p2 = primitive(right, ramps)
        # P is quadratic on this segment. Boole's five-node rule integrates P² exactly.
        p_quarter = primitive((3 * left + right) / 4, ramps)
        p_three_quarters = primitive((left + 3 * right) / 4, ramps)
        primitive_square += width * (
            7 * p0**2 + 32 * p_quarter**2 + 12 * p1**2
            + 32 * p_three_quarters**2 + 7 * p2**2
        ) / 90

        high, low = tent_sum(left, tents), tent_sum(right, tents)
        scores = {left: support_score(high), right: support_score(low)}
        for j in range(1, isqrt(high.numerator // high.denominator) + 1):
            level = j * (j + 1)
            if low < level < high:
                x = left + width * (high - level) / (high - low)
                scores[x] = Q(2 * j)
        for (x, gx), (y, gy) in pairwise(sorted(scores.items())):
            score_mean += (y - x) * (gx + gy) / 2
            score_square += (y - x) * (gx**2 + gx * gy + gy**2) / 3
    return score_mean, score_square, primitive_square


def container_test(target, cutoff=CUTOFF):
    tents = [(length, weight) for length, weight, _ in WINDOWS]
    ramps = [(length, weight * tilt) for length, weight, tilt in WINDOWS]
    mass = sum(c for _, c in tents)
    first = sum(c * length for length, c in tents)
    boundary = sum(c * length**2 * (Q(1, 6) + (1 - t)**2 / 3)
                   for length, c, t in WINDOWS)
    g0 = support_score(mass)
    mean, square, ramp_square = kernel_moments(tents, ramps)
    cost = NU * mass / 2 + (1 + 2 * NU) * first + boundary
    surplus = ((1 - 2 * NU) * (mean - NU * g0)
               - (1 + NU) * cutoff * g0 - cost / target - target)
    variance = (2 + 2 * NU) * (1 + NU) * (
        square + 2 * (ramp_square + NU * primitive(Q(0), ramps)**2) / target**2
    )
    return surplus, variance


def transcript_factor(ratio):
    p, q = ratio.numerator, ratio.denominator
    return 4**p * ratio**q * (ratio / (ratio - 1))**(p - q)


def deletion_constants():
    coefficient = TARGET / (1 - NU) - 1 + NU
    theta = RATIO * (1 - BETA - NU) / (RATIO + coefficient)
    gap = 1 - BETA - NU - theta
    assert gap > Q(1, 4) and gap * RATIO == coefficient * theta
    p, q = RATIO.numerator, RATIO.denominator
    # The p-th power of the entropy base is factor * delta**q.
    factor = transcript_factor(RATIO)
    scale = 2**160
    allowed = (1 - p * BETA**2) * scale**q / factor
    root = allowed.numerator // allowed.denominator
    assert q == 16
    for _ in range(4):
        root = isqrt(root)
    delta = Q(root, scale)
    assert factor * delta**q <= 1 - p * BETA**2 < factor * (delta + Q(1, scale))**q
    assert 0 < delta < BETA**2 and delta < 1 / (RATIO - 1)
    assert Q(1, 2) < theta < 1 - BETA
    tau = theta * delta
    assert 0 < tau <= NU / (4 * max(length for length, _, _ in WINDOWS))
    return coefficient, theta, delta, tau


def saving(delta, tau):
    # Smallest numerator of a dyadic coefficient c with c²(1-delta-delta²) >= (1-tau)².
    scale = 2**164
    host_density = 1 - delta - delta**2
    assert Q(1, 2) < host_density < 1
    needed = (scale * (1 - tau))**2 / host_density
    root = isqrt(needed.numerator // needed.denominator)
    numerator = root + int(root**2 < needed)
    assert (numerator - 1)**2 < needed <= numerator**2
    return scale - numerator


def size_threshold(delta, tau, count_factor_cubed):
    rate = BETA**2 / 4
    entropy_cost = (2 / (rate * delta))**6 * (count_factor_cubed / tau)**2
    fixed = {
        "short-window variance": (16 / (NU**2 * tau**2))**2,
        "integer windows": 200 / (NU * tau),
        "Erdős–Turán remainder": (2 / (NU * delta))**4,
        "host size": 32 / delta**3,
        "union probability": (4 / (rate * delta))**2,
    }

    def sufficient(exponent):
        size = 2**exponent
        return size >= max(fixed.values()) and size >= entropy_cost * (Q(7, 10) * exponent)**8

    low, high = 16, 32
    while not sufficient(high):
        low, high = high, 2 * high
    while high - low > 1:
        middle = (high + low) // 2
        if sufficient(middle):
            high = middle
        else:
            low = middle
    assert sufficient(high) and not sufficient(high - 1)
    return high


def bounds(value, places=6):
    scale = 10**places
    lower = (value.numerator * scale) // value.denominator
    return f"[{lower}/{scale}, {lower + 1}/{scale}]"


def check_previous_coefficient():
    ratio = Q(14403, 4)
    theta = ratio * (1 - BETA - NU) / (ratio + 3600)
    delta = Q(303, 2**7223)
    tau = theta * delta
    assert 1 - BETA - NU - theta == 3600 * theta / ratio > Q(1, 4)
    assert Q(1, 2) < theta < 1 - BETA and 0 < delta < BETA**2
    assert tau <= NU / (4 * max(length for length, _, _ in WINDOWS))
    assert delta < 1 / (ratio - 1)
    assert transcript_factor(ratio) * delta**4 <= 1 - ratio.numerator * BETA**2
    assert (1 - Q(1, 2**7229))**2 * (1 - delta - delta**2) >= (1 - tau)**2
    assert 4**3 * Q(3240000, 499) < 75**3
    return size_threshold(delta, tau, Q(75**3))


def main():
    for target, cutoff in ((TARGET, CUTOFF), (Q("67.01"), Q(1, 20))):
        gap, variance = container_test(target, cutoff)
        assert gap > 0 and gap**2 > variance
        print(f"Exceptional-set target {target}, cutoff {cutoff}")
        print("  A =", bounds(gap), " A² - variance =", bounds(gap**2 - variance))
    coefficient, theta, delta, tau = deletion_constants()
    margin_numerator = saving(delta, tau)
    count_factor_cubed = ((1 + NU) * (Q(2, 3) + Q(1, 128)))**3 * 9 / CUTOFF
    exponent = size_threshold(delta, tau, count_factor_cubed)
    print("Container coefficient K in", bounds(coefficient))
    print("theta in", bounds(theta, 9))
    print(f"Deletion probability = {delta * 2**160} / 2^160")
    print(f"THEOREM: delta_* = {margin_numerator} / 2^164, N_0 = 2^{exponent}")
    assert Q(margin_numerator, 2**164) > Q(21, 2**151)
    print(f"With K = 3600: saving 2^-7229 for N >= 2^{check_previous_coefficient()}")


if __name__ == "__main__":
    main()
