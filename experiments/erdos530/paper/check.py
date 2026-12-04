"""Exact checks for the two numerical deductions in gap.tex. Run with python3 -B."""

from fractions import Fraction
from math import ceil
from pathlib import Path
from runpy import run_path


KAPPA = Fraction(31, 32)
LAMBDA_MIN = Fraction(4, 10**6)
OUTER_EXCESS = Fraction(7, 32)


def check_limit(slope, root_bracket, coefficient_bracket):
    """Bracket the crossover root and the resulting coefficient by rational signs."""
    root_lower, root_upper = map(Fraction, root_bracket)
    coefficient_lower, coefficient_upper = map(Fraction, coefficient_bracket)

    def polynomial(q):
        return 7 * (slope + 1) * q**2 - 39 * slope * q + 31 * slope

    assert 0 < root_lower < root_upper < 1
    assert 14 * (slope + 1) < 39 * slope  # strictly decreasing on [0, 1]
    assert polynomial(root_lower) > 0 > polynomial(root_upper)
    assert LAMBDA_MIN < OUTER_EXCESS / slope < Fraction(1, 100)
    high_endpoint = root_upper + slope * (1 - root_lower) * LAMBDA_MIN
    assert high_endpoint < Fraction("0.96313") < KAPPA
    assert coefficient_lower**2 * root_upper < KAPPA**2
    assert KAPPA**2 < coefficient_upper**2 * root_lower
    print(f"D={slope}: {root_bracket[0]} < q* < {root_bracket[1]}, "
          f"{coefficient_bracket[0]} < coefficient < {coefficient_bracket[1]}.")


def check_finite_host():
    """Use the accepted three-pass count with a single concentration bound."""
    experiments = Path(__file__).resolve().parents[1]
    threshold = run_path(str(experiments / "upper-threshold-k7" / "check.py"))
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


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the arithmetic checks with assertions enabled.")
    check_limit(96, ("0.96308683", "0.96308684"), ("0.98714054", "0.98714056"))
    check_limit(95, ("0.96311489", "0.96311490"), ("0.98712616", "0.98712618"))
    check_finite_host()
