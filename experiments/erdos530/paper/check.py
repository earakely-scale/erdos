"""Exact arithmetic for the finite and limiting coefficients in gap.tex."""

from fractions import Fraction
from math import ceil, lcm
from pathlib import Path
from runpy import run_path


KAPPA = Fraction(31, 32)
LAMBDA_MIN = Fraction(4, 10**6)
OUTER_EXCESS = Fraction(7, 32)
COUPLED_S = Fraction(6997, 1000)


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


def check_coupled_host(threshold, peak):
    """Evaluate the new last pass and enclose both endpoint rates at the first host."""
    gamma = Fraction(986629, 10**6)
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
    last_outsiders = COUPLED_S / 32 + set_aside(last) + xi
    width = KAPPA + last_outsiders + xi
    assert 0 < last_outsiders < min(last.beta, second_outsiders)
    assert second_outsiders < Fraction(".51")
    assert width == old_width - (threshold["S"] - COUPLED_S) / 32
    assert width < Fraction("1.187406386") < 2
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
    assert 32**2 * peak * (e + 2 * discarded) < Fraction("2.62e-20") < Fraction(1, 250)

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
    for x, u, left, right in (
        (1 - crossing, width + e, "1.40947e-9", "1.40948e-9"),
        (x0, 1 + 95 * LAMBDA_MIN + e, "1.3935e-6", "1.3936e-6"),
    ):
        assert x <= u <= 2 * x
        lower = (KAPPA - f) * log_y[0] - (2 * x - u) * log_A[1] - (u - x) * log_B[1]
        upper = (KAPPA - f) * log_y[1] - (2 * x - u) * log_A[0] - (u - x) * log_B[0]
        assert count < Fraction("1.4012e-9") < Fraction(left) < lower <= upper < Fraction(right)
        print(f"0.986629 from 2^512: log count < 1.4012e-9, {left} < corner rate < {right}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the arithmetic checks with assertions enabled.")
    experiments = Path(__file__).resolve().parents[1]
    threshold = run_path(str(experiments / "upper-threshold-k7" / "check.py"))
    check_limit(96, OUTER_EXCESS, (679, -3744, 2976),
                ("0.96308683", "0.96308684"), ("0.98714054", "0.98714056"), "0.96313")
    check_limit(95, OUTER_EXCESS, (672, -3705, 2945),
                ("0.96311489", "0.96311490"), ("0.98712616", "0.98712618"), "0.96313")
    check_finite_host(threshold)
    peak = check_coupled_cover()
    check_coupled_host(threshold, peak)
    check_limit(95, (COUPLED_S - 1) / 32, (575712, -3609715, 2945000),
                ("0.96409665161", "0.96409665162"), ("0.98662343", "0.98662345"), "0.96412")
