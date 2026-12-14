"""Exact arithmetic for the finite and limiting coefficients in gap.tex."""

import sys
from fractions import Fraction
from math import ceil, lcm
from pathlib import Path
from runpy import run_path


KAPPA = Fraction(31, 32)
LAMBDA_MIN = Fraction(4, 10**6)
OUTER_EXCESS = Fraction(7, 32)
COUPLED_S = Fraction(6997, 1000)
CAPPED_S = Fraction(6971, 1024)


def check_two_tents():
    """Recover the discrete kernel, clipped domain, and limiting coefficient."""
    slope = Fraction(25, 2)
    sigma = 1 / slope
    kappa = 1 - sigma
    narrow, broad = Fraction(1, 12), Fraction(6)

    def tent(width, x):
        return max(1 - abs(x) / width, 0) / width

    weights = []
    for d in range(-73, 74):
        x = Fraction(d, 12)
        weight = (tent(narrow, x) + 3 * tent(broad, x)) / 4
        assert 576 * weight == max(72 - abs(d), 0) + 1728 * (d == 0)
        weights.append(weight)
    assert sum(weights) == 12 and max(weights) == Fraction(25, 8)

    clipped = sum(1 for a in range(721) for b in range(a, 721) if a + b >= 150)
    assert clipped == 254581 and 12 * slope == 150
    assert 1 + 4800 * sigma == 385 < 401
    assert Fraction(1, 50) - sigma / 6 == Fraction(1, 150)
    assert kappa == Fraction(23, 25)
    assert Fraction("0.95916630")**2 < kappa < Fraction("0.95916631")**2
    print("Two tents on 254581 clipped cases. The rounding margin is 1/150.")
    print("Slope 25/2 gives sqrt(23/25) strictly between 0.95916630 and 0.95916631.")


def check_sharper_thresholds(source):
    """Recompute both finite tables in the manuscript using the certified arithmetic."""
    q = Fraction(23, 25)
    delta = 1 - q
    slope = 1 / delta
    rho = source["ROOT_LO"]
    log_two_upper = Fraction(7, 10)
    assert rho**2 <= q < (rho + Fraction(1, 10**20))**2
    assert source["Q"] == q and source["DELTA"] == delta and source["SLOPE"] == slope
    assert source["PEAK"] == Fraction(25, 8) and source["LOG2_UPPER"] == log_two_upper
    assert 39 * 401**3 <= 2**32 and 8 * 13**2 * Fraction(9, 8) == 1521
    assert 1 + log_two_upper + log_two_upper**2 / 2 + log_two_upper**3 / 6 > 2
    rows = (
        ("0.96", 342, 27, 13, ".045", ".898", ".994"),
        ("0.9595", 370, 30, 14, ".029", ".898", ".942"),
        ("0.95917", 506, 44, 20, ".029", ".898", ".840"),
        ("0.95916631", 698, 63, 30, ".029", ".898", ".908"),
        ("0.9591663046627", 1024, 95, 45, ".029", ".160", ".383"),
    )
    for coefficient, exponent, level, precision, first_ratio, last_ratio, cost_ratio in rows:
        b = exponent // 2
        assert 2 * b == exponent
        m, L = 2**b, 2**level
        eta = Fraction(1, 2**precision)
        target = Fraction(coefficient) * rho
        max_radius = 3 / eta
        assert Fraction(1, 2) < q < target <= 1 - Fraction(1, m)
        assert target**2 <= Fraction(coefficient)**2 * q
        assert m >= 10**14 / delta**2 and 2 * max_radius <= m and eta <= Fraction(1, 4)
        first_record, first_cost = source["record"](401, level + 18)
        second_record, second_cost = source["record"](2, level)
        assert target - first_record >= q and target - second_record >= q + eta
        assert Fraction(2 * (1 + 8 * L**3), m) <= eta**2 / 4

        first = source["incidence_coefficients"](m, 401, level + 18, 12, 2)
        second = source["incidence_coefficients"](m, 2, level, level + 11, 3 * L**2)
        first_error = source["error"](first, slope)
        last_error = source["error"](second, max_radius)
        margin = Fraction(1, 50) - delta / 6
        assert 50 * first_error < Fraction(first_ratio) < 1
        assert second[0] / margin < Fraction(".510") < 1
        assert last_error / (margin + 2 * eta * max_radius) < Fraction(last_ratio) < 1

        z = target - second_record - q * (1 + eta)
        assert z > 0
        rate = z**2 / (2 * q * delta * (1 + eta))
        outer, mode = source["outer_cost"](m, b)
        cost = outer + first_cost + second_cost + mode
        assert cost / rate < Fraction(cost_ratio) < 1
        n = ceil(q * m**2)
        host = n // q
        assert (n - 1) // q < m**2 <= host <= 2 * n
        assert n <= host and n < q * (host + 1) < n + 1
        if exponent == 342:
            assert Fraction(coefficient) == Fraction(24, 25)
            assert z > Fraction(".0006871") and cost < Fraction(".000003188")
            assert rate > Fraction(".000003207")
        print(f"{coefficient} from ceil((23/25) 2^{exponent}), cost/rate < {cost_ratio}.")


def check_limit(slope, excess, expected_polynomial, root_bracket, coefficient_bracket, endpoint_bound):
    """Bracket the crossover root and the resulting coefficient by rational signs."""
    root_lower, root_upper = map(Fraction, root_bracket)
    coefficient_lower, coefficient_upper = map(Fraction, coefficient_bracket)

    # At the crossover the mean is (1 + excess)q - excess(1 + 1/slope)q².
    coefficients = (excess * (slope + 1) / slope, -(1 + excess), KAPPA)
    scale = lcm(*(value.denominator for value in coefficients))
    leading, linear, constant = (scale * value for value in coefficients)
    assert (leading, linear, constant) == expected_polynomial

    def polynomial(q):
        return (leading * q + linear) * q + constant

    assert 0 < root_lower < root_upper < 1
    assert leading > 0 and 2 * leading + linear < 0
    assert polynomial(root_lower) > 0 > polynomial(root_upper)
    assert LAMBDA_MIN < excess / slope < Fraction(1, 100)
    high_endpoint = root_upper + slope * (1 - root_lower) * LAMBDA_MIN
    assert high_endpoint < Fraction(endpoint_bound) < KAPPA
    assert coefficient_lower**2 * root_upper < KAPPA**2
    assert KAPPA**2 < coefficient_upper**2 * root_lower
    print(f"Width excess {excess}, slope {slope}: {root_bracket[0]} < q* < {root_bracket[1]}, "
          f"{coefficient_bracket[0]} < coefficient < {coefficient_bracket[1]}.")


def check_finite_host(threshold):
    """Use the accepted three-pass count with a single concentration bound."""
    q = (KAPPA * 78 / 77)**2
    delta = 1 - q
    minimum_m = 2**256
    minimum_n = ceil(q * minimum_m**2)
    host = minimum_n // q
    assert Fraction(1, 2) < q < 1 and q * Fraction(77, 78)**2 == KAPPA**2
    assert (minimum_n - 1) // q < minimum_m**2 <= host
    assert minimum_n <= 2**512 and minimum_n <= host <= 2 * minimum_n
    assert q * host <= minimum_n < q * (host + 1) < minimum_n + 1
    residuals, count, width, record, independence = threshold["costs"](minimum_n, q)
    assert all(value < 0 for value in residuals)
    assert width < Fraction("1.21872") < 1 + OUTER_EXCESS
    assert count < Fraction(2, 10**9)

    record_bound = Fraction(64, 2**40)
    interval_error = Fraction(52, 2**32)
    assert record <= record_bound and independence <= 1 + interval_error
    crossover = OUTER_EXCESS / 96
    high = q + q**2 * interval_error + 96 * q * delta * LAMBDA_MIN
    middle = q + q * (96 * delta - q) * crossover
    z = Fraction(1, 25000)
    assert KAPPA - record_bound - max(high, middle) - z > Fraction(2, 10**5)
    assert 0 < z < 2 * (1 + OUTER_EXCESS) * delta
    assert z**2 / (4 * (1 + OUTER_EXCESS) * delta) > Fraction(8, 10**9)
    print("77/78 from 2^512: log count < 2e-9, tail rate > 8e-9, mean slack > 2e-5.")

    rounding = Fraction(1, minimum_m)
    refined_crossover = (OUTER_EXCESS - rounding) / 95
    assert LAMBDA_MIN < crossover < refined_crossover < Fraction(1, 100)
    assert 95 * refined_crossover + rounding == OUTER_EXCESS
    finite_mean = q**2 * (1 - refined_crossover) + q * delta * (1 + OUTER_EXCESS)
    limiting_mean = q + q * (95 * delta - q) * OUTER_EXCESS / 95
    assert finite_mean == limiting_mean + q**2 * rounding / 95


def check_coupled_cover():
    """Evaluate the incidence losses for the two allocation tables at m = 2^240."""
    mesh = 16
    tent_masses = (4, 2, 7, 10, 5, 37, 10)
    assert sum(tent_masses) == 75
    peak = Fraction(mesh, 4) + sum(
        Fraction(mass, 100 * h) for h, mass in enumerate(tent_masses, 1)
    )
    assert peak == Fraction(2929, 700)
    epsilon = Fraction(1, 1250)
    m = 2**240
    eighth_root = 2**30
    for R, initial, pool, heavy, discard, error_bound, pairs in (
        (32, 5, Fraction(1, 3), 18, 183, "0.001461", 131841),
        (100, 2, Fraction(1, 10), 12, 49, "0.003819", 1282401),
    ):
        n = mesh * R
        assert (n + 1) * (n + 2) // 2 == pairs
        assert (COUPLED_S + epsilon) / R + Fraction(1, m) < pool
        assert R * (3 * pool * (1 + pool))**2 / heavy**4 < epsilon
        assert Fraction(32 * initial * R, eighth_root) < Fraction(1, 100000)
        error = R**2 * peak * (Fraction(1, m) + Fraction(2 * discard, eighth_root))
        assert error < Fraction(error_bound) < Fraction(1, 250)
        assert COUPLED_S + epsilon - 1 + Fraction(R, m) < Fraction(2999, 500)
        print(f"R={R}: incidence error < {error_bound} < 1/250, K = 2999/500.")
    return peak


def log_near_one(value):
    """Fourth and fifth partial sums bracket log(1 + t) for these tilts."""
    t = value - 1
    assert 0 <= t <= Fraction(1, 1000)
    lower = t - t**2 / 2 + t**3 / 3 - t**4 / 4
    return lower, lower + t**5 / 5


def check_coupled_host(threshold, peak, coefficient, allocation, width_bound, rate_brackets):
    """Evaluate the last pass of an earlier row and enclose its two corner rates."""
    gamma = Fraction(coefficient)
    q = (KAPPA / gamma)**2
    m = 2**256
    e = Fraction(1, m)
    first_n = ceil(q * m**2)
    assert Fraction(1, 2) < q < 1 and q * gamma**2 == KAPPA**2
    assert (first_n - 1) // q < m**2 == first_n // q
    assert first_n <= m**2 <= 2 * first_n and gamma < Fraction(74, 75)
    assert q * m**2 <= first_n < q * (m**2 + 1) < first_n + 1

    # The three counting fractions use only the input width to each pass.
    residuals, count, old_width, record, independence = threshold["costs"](first_n, q)
    assert residuals[0] < Fraction("-.028") and residuals[1] < Fraction("-.171")
    assert count < Fraction("1.4012e-9")
    middle, last = threshold["PASSES"][1:]
    xi = threshold["ROUNDING"]
    assert xi == Fraction(1, 2**74)

    def set_aside(cuts):
        return 2 * (cuts.beta * cuts.heavy / (cuts.heavy**2 - 2 * cuts.beta))**2

    second_outsiders = Fraction(1, 2) + set_aside(middle) + xi
    last_outsiders = allocation / 32 + set_aside(last) + xi
    width = KAPPA + last_outsiders + xi
    assert 0 < last_outsiders < min(last.beta, second_outsiders)
    assert second_outsiders < Fraction(".51")
    assert width == old_width - (threshold["S"] - allocation) / 32
    assert width < Fraction(width_bound) < 2
    D, T, V = last.degree, last.triples, last.quadruples
    P = 2 * D
    insert = Fraction(D + P, T) + Fraction(3 * T + (P + 3) * (D + P), V)
    assert 0 < insert < 1
    c_plus = (Fraction(1, D) + insert) / (1 - insert)
    c_minus = (Fraction(1, D) + Fraction(P, T) + Fraction(2 * T + (P + 3) * P, V)) / (1 - insert)
    last_record = c_plus * second_outsiders - c_minus * last_outsiders
    assert 0 < last_record < c_plus * Fraction(".51") < Fraction(1, 32 * 100000)
    discarded = ((4 * last.heavy * last.beta * D + 2) / 2**128
                 + last.beta * (17 * D + 2 * V + 12 * T + 2) / m)
    incidence_error = 32**2 * peak * (e + 2 * discarded)
    assert incidence_error < Fraction("2.62e-20") < Fraction(1, 250)
    # Every cap is at most .03, including the zero caps of the original table.
    assert incidence_error + 2 * (32 * e) * allocation * Fraction(".03") < Fraction(1, 100000)

    f = Fraction(64, 2**40)
    x0 = 1 + Fraction(52, 2**32)
    assert record <= f < KAPPA and independence <= x0
    crossing = (width - 1) / 95
    assert LAMBDA_MIN < crossing < Fraction(1, 100)
    assert 1 + 95 * crossing + e == width + e
    tilt = Fraction(10003, 10000)
    A = 1 - q + q * tilt
    B = (1 - q)**2 + (1 - (1 - q)**2) * tilt
    assert A**2 > B > A > 1
    log_y = log_near_one(tilt)
    log_A = log_near_one(A)
    log_B = log_near_one(B)
    corners = ((1 - crossing, width + e), (x0, 1 + 95 * LAMBDA_MIN + e))
    for (x, u), (left, right) in zip(corners, rate_brackets, strict=True):
        assert x <= u <= 2 * x
        lower = (KAPPA - f) * log_y[0] - (2 * x - u) * log_A[1] - (u - x) * log_B[1]
        upper = (KAPPA - f) * log_y[1] - (2 * x - u) * log_A[0] - (u - x) * log_B[0]
        assert count < Fraction("1.4012e-9") < Fraction(left) < lower <= upper < Fraction(right)
        print(f"{coefficient} from 2^512: log count < 1.4012e-9, {left} < corner rate < {right}.")


def check_marginal():
    """Scalar claims of the squared-marginal section and Theorem A (version 10)."""
    def d(q):
        return q * (2 + q**3) / 3

    grid = [Fraction(a, b) for b in (2, 3, 5, 7, 10, 64) for a in range(1, b)]
    for q in grid:
        h = q * (1 - q)
        assert 1 - h / q == q and q - h == q**2
        # 2 * int_0^h (1 - u/q)^2 du + (q - h) q^2 = d(q)
        integral = h - h**2 / q + h**3 / (3 * q**2)
        assert 2 * integral + (q - h) * q**2 == d(q) == 2 * q * (1 - q**3) / 3 + q**4
        # 2 int_0^h (p-u)_+ du + (q-h)(p-h)_+ = p^2 + (p-h)_+(q-p) >= p^2 on [0, q]
        for j in range(0, 41):
            p = q * j / 40
            lo = min(p, h)
            lhs = 2 * (p * lo - lo**2 / 2) + (q - h) * max(p - h, 0)
            assert lhs == p**2 + max(p - h, 0) * (q - p) >= p**2
        assert d(q) - q**2 == q * (1 - q)**2 * (2 + q) / 3 >= 0
        clique = q / (2 - q)
        assert d(q) - clique == q * (1 - q)**3 * (1 + q) / (3 * (2 - q)) > 0
        for n in range(1, 8):
            priority = sum((q * (1 - q)**(i - 1))**2 for i in range(1, n + 1))
            assert priority == q * (1 - (1 - q)**(2 * n)) / (2 - q) < clique
        assert 0 <= 1 - d(q) <= 2 * (1 - q)
    half = Fraction(1, 2)
    assert sum((half * half**i)**2 for i in range(2)) == Fraction(5, 16)
    assert half / (2 - half) == Fraction(1, 3) and d(half) == Fraction(17, 48)

    two_thirds = Fraction(2, 3)
    assert Fraction("0.81649658")**2 < two_thirds < Fraction("0.81649659")**2
    assert (Fraction("0.81650") - Fraction(4, 10**6))**2 < two_thirds
    assert Fraction("0.81650") < Fraction(41, 50)
    rows = [(Fraction(1, 2), "0.595122", "0.84163"), (Fraction(1, 64), "0.10206249", "0.81650")]
    for q, k, c in rows:
        k, c = Fraction(k), Fraction(c)
        assert d(q) < k**2 and k**2 < c**2 * q
        assert (2 + q**3) / 3 < c**2
    print("Theorem A: d(q) identities, clique gap, sqrt(2/3) < 0.81649659 and both rows pass.")


def check_paired_slope(experiments):
    """Use the independent finite checks for the version 9 theorem and its six rows."""
    source = run_path(str(experiments / "upper-slope2" / "verify_slope2.py"))
    q = source["q"]
    assert q == Fraction(186757, 216000) < Fraction("0.92985") ** 2
    assert all(source["global_checks"]().values())
    expected_rows = [(214, "0.94"), (232, "0.935"), (272, "0.931"),
                     (332, "0.93"), (364, "0.9299"), (452, "0.92985")]
    assert [(2 * row[0], row[-1]) for row in source["ROWS"]] == expected_rows
    for row in source["ROWS"]:
        checks, bounds = source["check_row"](*row)
        assert all(checks.values()), [name for name, holds in checks.items() if not holds]
        if row[0] == 166:
            assert bounds["werr_ratio"] < Fraction("0.999")
            assert bounds["count_ratio"] < Fraction("0.964")
    print(f"Version 9 theorem: q = {q}, sqrt(q) < 0.92985; all six finite rows pass.")

    # The finer grid changes only the half-spacing used in the slope calculation.
    delta = (source["beta"] - Fraction(1, 480) ** 2 / source["R_min"]) / 2
    fine_q = 1 - delta
    assert fine_q == Fraction(11950873, 13824000) < Fraction("0.92978590") ** 2
    assert fine_q < q and 0 < 1 / delta - 2 / source["beta"] < Fraction(1, 10000)
    print(f"Finer grid: q = {fine_q}, sqrt(q) < 0.92978590 (authors' certificate).")


def check_slope(experiments):
    """Recompute the v8 constants: slope, limit, kernel, case count and the four finite rows."""
    mesh, span, edge, clip, cap, stride = 320, 186, 82, 79, 1860, 4
    narrow, beta = Fraction(5, 16), Fraction(243, 1000)
    rho = Fraction(stride, 2 * mesh)
    slope = 2 / (beta - rho**2)
    q = 1 - 1 / slope
    assert rho == Fraction(1, 160) and slope == Fraction(256000, 31099) < Fraction(33, 4)
    assert q == Fraction(224901, 256000) and 2 * (1 - q) == beta - rho**2
    assert Fraction("0.93729372")**2 < q < Fraction("0.93729373")**2

    # W(j/d) = d K_j with K_j = a[j = 0] + (1 - a)(k - |j|)_+ / k^2, and V(j/d) = d B_j.
    kernel = {j: narrow * (j == 0) + (1 - narrow) * max(span - abs(j), 0) / span**2
              for j in range(-span, span + 1)}
    transfer = {j: (1 - narrow) * min(clip, max(span - abs(j), 0)) / span**2 for j in kernel}
    assert sum(kernel.values()) == 1 and all(0 <= transfer[j] <= kernel[j] for j in kernel)
    peak = mesh * kernel[0]
    assert peak == Fraction(9410, 93) == mesh * (narrow + (1 - narrow) / span)
    assert edge < mesh // 2 and cap == 10 * span and cap > 2 * span + 2 * edge + 3

    cases = sum(1 for a in range(cap + 1) for b in range(max(a, mesh - a), cap + 1)
                if (a + b) % stride == 0)
    assert cases == 426981
    print(f"Slope 256000/31099 < 33/4, q = 224901/256000, sqrt(q) < 0.93729373, "
          f"W(0) = 9410/93, {cases} reflected arm pairs.")

    folder = experiments / "upper-slope"
    sys.path.insert(0, str(folder))
    try:
        source = run_path(str(folder / "check.py"))
    finally:
        sys.path.remove(str(folder))
    assert source["SLOPE"] == slope and source["Q"] == q and source["PEAK"] == peak
    assert source["BETA"] == beta and source["RADIUS_ERROR"] == rho
    rows = ((192, "0.011", "0.95"), (224, "0.0025", "0.94"),
            (256, "0.00065", "0.938"), (384, "0.0000058", "0.9373"))
    for exponent, gamma, coefficient in rows:
        # Asserts the outer row (3), the width errors (11) at R = 1 and R_*, and K(m) < D_*.
        source["finite"](exponent, Fraction(gamma), Fraction(coefficient))
        kappa, c = q + Fraction(gamma), Fraction(coefficient)
        assert kappa**2 <= c**2 * q and kappa < c
        # N >= 2^(2b) and M = floor(N/q) give N <= M <= 2N and sqrt(M) >= 2^b.
        n = 2**(2 * exponent)
        host = n // q
        assert n <= host <= 2 * n and Fraction(1, 2) < q < 1
    assert Fraction("0.94") < Fraction(24, 25) and Fraction("0.9373")**2 > q
    source["floor_check"]()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the arithmetic checks with assertions enabled.")
    experiments = Path(__file__).resolve().parents[1]
    check_marginal()
    check_paired_slope(experiments)
    check_slope(experiments)
    check_two_tents()
    check_sharper_thresholds(run_path(str(experiments / "upper-sharper-threshold" / "check.py")))
    threshold = run_path(str(experiments / "upper-threshold-k7" / "check.py"))
    check_limit(96, OUTER_EXCESS, (679, -3744, 2976),
                ("0.96308683", "0.96308684"), ("0.98714054", "0.98714056"), "0.96313")
    check_limit(95, OUTER_EXCESS, (672, -3705, 2945),
                ("0.96311489", "0.96311490"), ("0.98712616", "0.98712618"), "0.96313")
    check_finite_host(threshold)
    peak = check_coupled_cover()
    check_coupled_host(threshold, peak, "0.986629", COUPLED_S, "1.187406386",
                       (("1.40947e-9", "1.40948e-9"), ("1.3935e-6", "1.3936e-6")))
    check_limit(95, (COUPLED_S - 1) / 32, (575712, -3609715, 2945000),
                ("0.96409665161", "0.96409665162"), ("0.98662343", "0.98662345"), "0.96412")
    check_coupled_host(threshold, peak, "0.986539", CAPPED_S, "1.181489",
                       (("1.5427e-9", "1.83e-9"), ("1.34e-6", "1.35e-6")))
    check_limit(95, (CAPPED_S - 1) / 32, (30048, -193575, 158720),
                ("0.96427416538", "0.96427416540"), ("0.98653261", "0.98653263"), "0.96430")
