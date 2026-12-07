"""Independent rational replay of the finite thresholds in NOTES.md, §§1–5.

Run directly with Python 3.10+. --stage j applies the rescaling in Corollary 2
to each base row. Incidence and cost ratios are rounded up, z/eta down.
"""

import argparse
from fractions import Fraction
from math import ceil, isqrt


Q = Fraction(23, 25)
DELTA = 1 - Q
SLOPE = 1 / DELTA
GRID_MARGIN = Fraction(1, 50)
SECOND_MARGIN = GRID_MARGIN - DELTA / 6
W_ZERO = Fraction(1, 4) * 12 + Fraction(3, 4) / 6
OUTER_CAPACITY = 401
INNER_CAPACITY = 2
TRIPLE_FRACTION = Fraction(1, 10_000)  # r in upper-large-deficit §5
RHO_UNIT = 10**20
RHO = Fraction(isqrt(Q.numerator * RHO_UNIT**2 // Q.denominator), RHO_UNIT)

# c, B, log2(L2), log2(1/eta), published upper ratios (in thousandths).
ROWS = (
    ("0.96", 342, 27, 13, (45, 510, 898, 994)),
    ("0.9595", 370, 30, 14, (29, 510, 898, 942)),
    ("0.95917", 506, 44, 20, (29, 510, 898, 840)),
    ("0.95916631", 698, 63, 30, (29, 510, 898, 908)),
    ("0.9591663046627", 1024, 95, 45, (29, 510, 160, 383)),
)


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def log_bracket(n):
    """Bound log(n) by the atanh series and a geometric bound on its tail."""
    t = Fraction(n - 1, n + 1)
    terms = 20
    lower = 2 * sum(t**k / k for k in range(1, 2 * terms, 2))
    first = 2 * terms + 1
    return lower, lower + 2 * t**first / (first * (1 - t**2))


LOG2_LO, LOG2_HI = log_bracket(2)
LOG3_LO, _ = log_bracket(3)


def ceil_sqrt(n):
    """Integer upper bound on the square root of a positive integer."""
    return 1 + isqrt(n - 1)


def incidence_error(capacity, level, multiplicity, h, m, radius):
    """Evaluate (7)–(8) before collecting C0, C1, C2. Also works at R=0."""
    # R |B'| <= 13m and |S| <= 9m/8. Multiply the losses by R² first,
    # so the heavy-map contribution is defined at the polynomial endpoint 0.
    scaled_outsiders = 13 * m
    seed_bound = Fraction(9 * m, 8)
    heavy = 8 * scaled_outsiders**2 * multiplicity * seed_bound / (h**2 * m)
    loss_per_edge = 1 + 300 * multiplicity + 8 * h * ceil_sqrt(m)
    edge = radius * scaled_outsiders * level * loss_per_edge
    progressions = 2**16 * m * ceil_sqrt(m * level)
    quads = capacity * m * level**3
    excess = 4 * quads
    other = radius**2 * (48 * progressions + 100 * quads + 2 * excess + capacity * m)
    return W_ZERO * (heavy + edge + other) / m**2


def outer_cost(b):
    """Return bounds for p³, the cube of the sampling cost, and the floor/mode cost."""
    m = 2**b
    log_m = b * LOG2_HI
    log_M = 2 * log_m
    p_cubed = 324 * log_M / (TRIPLE_FRACTION * DELTA * m)
    return p_cubed, (2 * log_M)**3 * p_cubed, (log_M + 3 * log_m) / m


def record_cost(fraction, level_exponent):
    # log(2^ell/12) = (ell-2)log(2) - log(3).
    return fraction * (1 + (level_exponent - 2) * LOG2_HI - LOG3_LO)


def cost_below(fixed, sampling_cubed, budget):
    difference = budget - fixed
    return difference > 0 and sampling_cubed < difference**3


def cost_thousandths(fixed, sampling_cubed, rate):
    """Smallest j/1000 whose product with the rate strictly exceeds the cost bound."""
    check(cost_below(fixed, sampling_cubed, rate), "enumeration and mode cost >= tail rate")
    lo, hi = 0, 1000
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if cost_below(fixed, sampling_cubed, rate * mid / 1000):
            hi = mid
        else:
            lo = mid
    return hi


def host_size(n):
    return n * Q.denominator // Q.numerator


def verify_row(c, base_exponent, level_exponent, eta_exponent, printed, stage):
    # stage.bit_length() = ceil(log2(stage+1)), also at stage zero.
    e = stage.bit_length()
    b = base_exponent // 2 + 10 * stage + 4 * e
    m = 2**b
    ell = level_exponent + 2 * stage + e
    level2 = 2**ell
    level1 = 2**18 * level2
    h1, h2 = 2**12, 2**11 * level2
    multiplicity1, multiplicity2 = 2, 3 * level2**2
    eta = Fraction(1, 2**(eta_exponent + stage))
    kappa = Q + (Fraction(c) * RHO - Q) / 2**stage
    f1 = Fraction(12 * OUTER_CAPACITY, level1)
    f2 = Fraction(12 * INNER_CAPACITY, level2)
    radius_max = 3 / eta

    check(base_exponent % 2 == 0 and b * LOG2_LO > 4, "cutoff and monotonicity")
    check(base_exponent // 2 >= 14 and 2**level_exponent >= 8 * 12,
          "logarithmic scaling hypotheses")
    check(m * DELTA**2 >= 10**14, "outer size hypothesis")
    check(Q < kappa <= 1 - Fraction(1, m), "integer seed size")
    check(kappa**2 <= Fraction(c)**2 * Q, "conversion to the host coefficient")
    check(12 <= level2 <= level1 and level1**2 <= m, "level hypotheses")
    check(0 < eta <= Fraction(1, 4) and 2 * radius_max <= m, "radius and seed range")
    check(SLOPE <= radius_max and 2 / eta + Fraction(1, 12) <= radius_max,
          "rounded grid radius")
    check(26 * multiplicity1 <= h1**2 and 26 * multiplicity2 <= h2**2, "heavy-map hypothesis")
    check(2 * (level2**2 + 2 * level2 - 2) + 1 <= multiplicity2, "multiplicity bound")
    check(kappa - f1 >= Q and kappa - f2 >= Q + eta, "record margins")

    width = eta * m**2 / 2
    seed_excess = 4 * INNER_CAPACITY * m * level2**3
    window_error = (INNER_CAPACITY * m + 2 * seed_excess) / width
    check(window_error <= eta / 2, "second-pass seed window")
    first = incidence_error(OUTER_CAPACITY, level1, multiplicity1, h1, m, SLOPE)
    at_zero = incidence_error(INNER_CAPACITY, level2, multiplicity2, h2, m, 0)
    at_end = incidence_error(INNER_CAPACITY, level2, multiplicity2, h2, m, radius_max)
    ratios = (first / GRID_MARGIN, at_zero / SECOND_MARGIN,
              at_end / (SECOND_MARGIN + 2 * eta * radius_max))
    check(all(ratio < 1 for ratio in ratios), "incidence contradiction")

    z = kappa - f2 - Q * (1 + eta)
    check(z > 0, "positive Bernoulli tilt")
    rate = z**2 / (2 * Q * DELTA * (1 + eta))
    p_cubed, sampling_cubed, fixed = outer_cost(b)
    check(0 < p_cubed < 1, "outer sampling hypothesis")
    fixed += record_cost(f1, ell + 18) + record_cost(f2, ell)
    bounds = tuple(ceil(1000 * ratio) for ratio in ratios)
    bounds += (cost_thousandths(fixed, sampling_cubed, rate),)
    if stage == 0:
        check(all(v <= cap for v, cap in zip(bounds, printed)), "published ratio exceeded")

    cutoff = ceil(Q * m**2)
    check(host_size(cutoff - 1) < m**2 <= host_size(cutoff), "first eligible integer host")
    return 2 * b, bounds, (1000 * z) // eta


def check_common_inputs():
    check(RHO**2 <= Q < (RHO + Fraction(1, RHO_UNIT))**2, "floor of sqrt(q)")
    check(1 + 2 * 2400 * DELTA == 385 <= OUTER_CAPACITY, "fixed outer row")
    check(39 * OUTER_CAPACITY**3 <= 2**32, "global progression bound")
    check(Q * (1 + DELTA) == 1 - DELTA**2 and Q > Fraction(1, 2), "Bernoulli constants")
    check(W_ZERO == Fraction(25, 8) and 12 * SLOPE == 150, "kernel and grid start")
    check(SECOND_MARGIN == Fraction(1, 150), "second-pass strict margin")
    # Example from §5 of VERIFY.md, using the first row.
    gap = Fraction(ROWS[0][0]) * RHO - Q
    target_squared = Q * Fraction("0.95916630466255")**2
    check((Q + gap / 2**37)**2 <= target_squared < (Q + gap / 2**36)**2,
          "first stage attaining the example coefficient from the 24/25 row")
    # Increasing N by 23 increases M by 25. This exhausts the mode residues.
    for n in range(Q.numerator):
        host = host_size(n)
        check(n < Q * (host + 1) < n + 1 and n <= host <= 2 * n, "binomial mode")


def check_earlier_parameters():
    """The diagnostic at m=2^256 in §4, using the earlier proof's own choices."""
    m, level, height, j = 2**256, 2**30, 2**210, 2**179
    check(j**2 == 64**2 * m * level**3, "old multiplicity")
    check(28 * m * j == 917504 * height**2, "old heavy-map ratio")
    f = Fraction(32 * OUTER_CAPACITY, level)
    check(f > Fraction("0.0000119") and 2000 * f > Fraction("0.0239") > SECOND_MARGIN,
          "old record and grid loss")
    old_q = Fraction(23, 24)**2
    deviation = Fraction(1, 10_000)
    budget = deviation**2 / (8 * (1 - old_q))
    _, sampling_cubed, fixed = outer_cost(256)
    check(f > budget and cost_below(fixed, sampling_cubed, budget), "old entropy comparison")
    window_error = Fraction(10**7 * OUTER_CAPACITY * (1 + 8 * level**3), m)
    window = (1 + Fraction(1, 10**7)) * (1 + window_error)
    check(window <= (1 + Fraction(1, 10**6))**2, "old seed window")
    mean = f + old_q * max(1 + (SLOPE * (1 - old_q) - 1) * DELTA,
                           1 + Fraction(1, 10**6) + SLOPE * (1 - old_q) / 1000)
    check(mean < Q - deviation, "old conditional mean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", type=int, default=0, help="nonnegative j in §5 (default 0)")
    stage = parser.parse_args().stage
    if stage < 0:
        parser.error("--stage must be nonnegative")
    check_common_inputs()
    check_earlier_parameters()
    print(f"Stage {stage}. Ratios in thousandths, with upper and lower bounds as indicated.")
    print("base c             B(j)   pass 1 <=   pass 2 (0) <=   pass 2 (R*) <=   K/D* <=   z/eta >=")
    for row in ROWS:
        try:
            exponent, ratios, gap_lower = verify_row(*row, stage)
        except ArithmeticError as error:
            raise ArithmeticError(f"base B={row[1]}, j={stage}: {error}") from error
        first, zero, end, cost = ratios
        print(f"{row[0]:<17} {exponent:5} {first:11} {zero:15} {end:16} {cost:9} {gap_lower:10}")
    print("All five rows, the integer cutoffs and the earlier-parameter comparison passed.")


if __name__ == "__main__":
    main()
