"""Exact certificates for the two strong-Sidon bounds in NOTE.md (Python 3.10+)."""

from fractions import Fraction as Q
from itertools import pairwise


NU = Q(1, 2**32)
BETA = Q(1, 2**20)
GAMMA = BETA**2 / 4
# (window length in units of U, coefficient, ramp parameter)
WINDOWS = [
    (Q("68.7"), Q("4.57"), Q(".965")),
    (Q("24.2"), Q("13.76"), Q(".94")),
    (Q("9.65"), Q("25"), Q(".915")),
    (Q("5.43"), Q("27.56"), Q(".905")),
    (Q("2.23"), Q("48.4"), Q(".89")),
]


def decimal_floor(value, digits=6):
    """Format the lower endpoint on the decimal grid for a nonnegative value."""
    assert value >= 0
    scale = 10**digits
    whole, remainder = divmod(value * scale // 1, scale)
    return f"{whole}.{remainder:0{digits}d}"


def weight(x):
    return sum(c * max(0, 1 - x / length) for length, c, a in WINDOWS)


def integrate_envelope():
    """Integrate in the value of w on each affine piece of w(x)."""
    last_j = 1
    while last_j * (last_j + 1) < weight(0):
        last_j += 1
    g_zero = last_j - 1 + weight(0) / last_j
    integral = Q(0)
    square_integral = Q(0)
    breaks = sorted([Q(0)] + [length for length, c, a in WINDOWS])
    for left, right in pairwise(breaks):
        top, bottom = weight(left), weight(right)
        slope = (top - bottom) / (right - left)
        assert slope > 0
        covered = Q(0)
        for j in range(1, last_j + 1):
            low = max(bottom, j * (j - 1))
            high = min(top, j * (j + 1))
            if low >= high:
                continue
            covered += high - low
            u = j - 1 + Q(low, j)
            v = j - 1 + Q(high, j)
            integral += j * (v**2 - u**2) / (2 * slope)
            square_integral += j * (v**3 - u**3) / (3 * slope)
        assert covered == top - bottom
    return g_zero, integral, square_integral


def check_windows():
    g_zero, integral, square_integral = integrate_envelope()
    p_zero = Q(0)
    p_square_integral = Q(0)
    cost = Q(0)
    print("window length, contribution to Q0 (floored to six decimals)")
    for length, c, a in WINDOWS:
        assert c > 0 and 0 < a <= 1 and (100 * length).denominator == 1
        p_zero += c * a * length / 2
        window_cost = c * (NU / 2 + (1 + 2 * NU) * length
                           + length**2 * (Q(1, 6) + (1 - a)**2 / 3))
        cost += window_cost
        print(length, decimal_floor(window_cost))
        for other, d, b in WINDOWS:
            # Integral of (length-x)_+^2 (other-x)_+^2, via t = short-x.
            short = min(length, other)
            gap = abs(length - other)
            product = short**5 / 5 + gap * short**4 / 2 + gap**2 * short**3 / 3
            p_square_integral += c * a * d * b * product / (4 * length * other)

    # Separately check the integration rule quoted in the note on x^0,...,x^4.
    for power in range(5):
        moment = sum(c * i**power for i, c in enumerate((7, 32, 12, 32, 7)))
        assert (power + 1) * moment == 90 * 4**power
    print("g(0), p(0), G, G2, P2, Q0 (floored to six decimals)")
    print(*(decimal_floor(x) for x in
            (g_zero, p_zero, integral, square_integral, p_square_integral, cost)))
    for s, r, expected_a, expected_margin in [
        (Q("65.604"), Q(1, 70000), 67658613, 1896),
        (Q("67.01"), Q(1, 20), 67345447, 46868),
    ]:
        a_value = ((1 - 2 * NU) * (integral - NU * g_zero)
                   - (1 + NU) * r * g_zero - cost / s - s)
        v_value = ((2 + 2 * NU) * (1 + NU)
                   * (square_integral + 2 * (p_square_integral + NU * p_zero**2) / s**2))
        margin = a_value**2 - v_value
        assert expected_a < 10**6 * a_value < expected_a + 1
        assert expected_margin < 10**6 * margin < expected_margin + 1
        print(f"s={s}, r={r}: A={decimal_floor(a_value)}..., A^2-V0={decimal_floor(margin)}...")


def last_passing(test):
    """Largest nonnegative integer satisfying a decreasing predicate."""
    assert test(0)
    lo, hi = 0, 1
    while test(hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        middle = (lo + hi) // 2
        if test(middle):
            lo = middle
        else:
            hi = middle
    return lo


def deletion_numerator(ratio, grid_bits):
    # Raise the entropy base to p at epsilon=q/p and clear denominators.
    p, q = ratio.as_integer_ratio()
    slack = 1 - p * BETA**2
    assert slack > 0
    cap = (slack.numerator * q**q * (p - q)**(p - q) * 2**(grid_bits * q)
           // (slack.denominator * 4**p * p**p))
    return last_passing(lambda n: n**q <= cap)


def dyadic_exponent(bound):
    """Least nonnegative e such that 2^e >= bound, for positive bound."""
    e = max(0, bound.numerator.bit_length() - bound.denominator.bit_length())
    return e if 2**e >= bound else e + 1


def threshold(tau, delta, f_cubed):
    size_bounds = [(16 / (NU * tau)**2)**2, 200 / (NU * tau),
                   (2 / (NU * delta))**4, 32 / delta**3,
                   (4 / (GAMMA * delta))**2]
    size_exponents = [dyadic_exponent(bound) for bound in size_bounds]
    # F can be irrational. Only F^6 occurs after raising the union bound
    # to the sixth power, and this is the square of the rational F^3.
    factor = 64 * f_cubed**2 / ((GAMMA * delta)**6 * tau**2)

    def union_ratio(e):
        return 2**e / (factor * Q(7 * e, 10)**8)

    # 2^e/e^8 is increasing for e >= 16. All five size bounds together
    # already force e > 16. Find the break-even power by bisection.
    lo = max(size_exponents) - 1
    assert lo >= 16 and union_ratio(lo) < 1
    hi = 2 * lo
    while union_ratio(hi) < 1:
        hi *= 2
    while hi - lo > 1:
        middle = (lo + hi) // 2
        if union_ratio(middle) >= 1:
            hi = middle
        else:
            lo = middle
    print("least exponents for the five size bounds:", *size_exponents)
    print(f"union ratios at {lo}, {hi}: {decimal_floor(union_ratio(lo))}..., "
          f"{decimal_floor(union_ratio(hi))}...")
    return hi


def check_transfer(kappa, f_cubed, ratio, deletion_bits, saving_bits, expected):
    numerator = deletion_numerator(ratio, deletion_bits)
    delta = Q(numerator, 2**deletion_bits)
    theta = ratio * (1 - BETA - NU) / (ratio + kappa)
    tau = theta * delta
    drop = 1 - BETA - NU - theta
    assert Q(1, 2) < theta < 1 - BETA
    assert drop == kappa * theta / ratio and drop > Q(1, 4)
    assert 0 < delta < min(BETA**2, 1 / (ratio - 1))
    assert tau <= NU / (4 * max(length for length, c, a in WINDOWS))
    retention = 1 - delta - delta**2
    assert Q(1, 2) < retention < 1

    print(f"K={kappa}, R={ratio}, deletion probability={numerator}/2^{deletion_bits}")
    print(f"theta={decimal_floor(theta)}..., d0={decimal_floor(drop)}...")
    e = threshold(tau, delta, f_cubed)
    if kappa == 3600:
        assert tau <= Q(1, 1001) and 2**e >= (10**5 / tau**2)**2

    def valid_saving(n):
        z = Q(n, 2**saving_bits)
        return z <= 1 and (1 - z)**2 * retention >= (1 - tau)**2

    saving = last_passing(valid_saving)
    print(f"largest saving on this grid={saving}/2^{saving_bits}, N0=2^{e}")
    assert (numerator, saving, e) == expected


def main():
    check_windows()
    kappa = Q("65.604") / (1 - NU) - 1 + NU
    assert kappa < Q("64.605") and 172383 > 21 * 2**13 > 2**17
    print(f"five-window K={decimal_floor(kappa, 12)}...")
    fingerprint_factor = ((1 + NU) * Q(259, 384))**3
    check_transfer(kappa, fingerprint_factor * 9 * 70000, Q(1045, 16),
                   160, 164, (3951911, 172383, 1480))
    # The accepted K=3600 count and the alternate cutoff in NOTE.md §7.
    assert Q(4**3 * 3240000, 499) < 75**3
    assert fingerprint_factor * 9 / Q(499, 10000) < 75**3
    check_transfer(3600, 75**3, Q(14403, 4), 7223, 7229, (303, 1, 58138))


if __name__ == "__main__":
    main()
