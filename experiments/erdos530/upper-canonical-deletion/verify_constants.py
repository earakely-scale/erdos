"""Independently certify both rows at 2^512 and the K=96 row at 2^362.

All arithmetic uses integers or fractions. Monotonicity extending the
endpoint comparisons to larger hosts is proved in VERIFY.md, section 4.
"""

from fractions import Fraction
from math import floor, isqrt


# Integrate the four secants above 1/x on [1,2] with mesh 1/4.
LOG_TWO_UPPER = (
    Fraction(1, 2) + Fraction(4, 5) + Fraction(2, 3) + Fraction(4, 7) + Fraction(1, 4)
) / 4


def ceil_sqrt(value: Fraction) -> int:
    lower = isqrt(value.numerator // value.denominator)
    return lower if lower**2 == value else lower + 1


def deletion_bounds_fit(
    n_exponent: int, sigma: Fraction, error_limit: Fraction, entropy_limit: Fraction
) -> bool:
    """Bound e_m and B_m + P_m/m by rational comparisons at m = sqrt(2^n_exponent)."""
    assert n_exponent > 0 and n_exponent % 2 == 0
    m = 2**(n_exponent // 2)
    fourth_root_lower = isqrt(isqrt(m))
    eighth_root_lower = isqrt(fourth_root_lower)
    log_m_upper = (n_exponent // 2) * LOG_TWO_UPPER
    log_host_upper = 2 * log_m_upper
    error = Fraction(52, eighth_root_lower) + Fraction(64, fourth_root_lower)

    # Either covering gives |T| <= 2pm and p^3 <= 2*162*10^4*log(M)/(sigma*m).
    # Cube the cost 2p*log(M) and reserve space for the other two entropy terms.
    fingerprint_factor = 2 * 162 * 10**4
    fingerprint_cost_cubed = 8 * fingerprint_factor * log_host_upper**4 / (sigma * m)
    rounding_cost = log_host_upper / m
    graph_cost = 96 * log_m_upper / fourth_root_lower
    remaining = entropy_limit - rounding_cost - graph_cost
    return error < error_limit and remaining > 0 and fingerprint_cost_cubed < remaining**3


def verify_row(
    coefficient: int,
    max_deficit: Fraction,
    host_constant: int,
    expected_ratio: Fraction,
    threshold_exponent: int,
) -> None:
    delta = Fraction(2, 5 * coefficient)
    sigma = 12 * delta / 17
    ratio = 1 - delta / 5
    host_factor = 1 - delta - delta**2
    container_factor = 1 + coefficient * sigma
    tail_center = 1 - 2 * delta + delta * container_factor
    gap = 1 - sigma - tail_center
    assert ratio == expected_ratio and gap == delta / 85
    assert 0 < sigma <= max_deficit and container_factor == Fraction(109, 85)
    assert Fraction(1, 2) < host_factor < 1

    # Recover the common threshold with stronger error budgets on a doubling grid.
    common_exponent = 16
    while common_exponent <= 512 and not deletion_bounds_fit(
        common_exponent, sigma, gap / 64, gap**2 / 512
    ):
        common_exponent *= 2
    assert common_exponent == 512

    # At the lowest claimed endpoint for this row use the budgets from (1).
    assert deletion_bounds_fit(threshold_exponent, sigma, gap / 2, gap**2 / 8)
    n_min = 2**threshold_exponent
    m_min = isqrt(n_min)
    assert m_min**2 == n_min
    assert m_min >= 81 and m_min * sigma**2 >= host_constant and m_min * sigma >= 1
    assert gap**2 * m_min / 8 > 2

    # Also verify the coarser common dyadic bounds printed in the proof.
    assert 3240000 / sigma <= (2**12)**3
    assert 512**4 == (2**12)**3 and (2**85)**3 < 2**256
    printed_cost = Fraction(1, 2**60) + Fraction(512, 2**256) + Fraction(96 * 256, 2**64)
    printed_error = Fraction(52, 2**32) + Fraction(64, 2**64)
    assert printed_cost < gap**2 / 8 and printed_error < gap / 2

    if threshold_exponent == 362:
        # The rounded majorants printed in the note's smaller-threshold paragraph.
        assert LOG_TWO_UPPER < Fraction(7, 10) and 362 * Fraction(7, 10) < 256
        assert 3240000 / sigma < (2**11)**3 and 256**4 < (2**11)**3
        assert (2**60)**3 < m_min and Fraction(19, 16)**4 < 2
        graph_cost = Fraction(96 * 181 * 7 * 16, 10 * 19 * 2**45)
        printed_cost = Fraction(1, 2**37) + Fraction(256, m_min) + graph_cost
        printed_error = Fraction(52, 2**22) + Fraction(64, 2**45)
        assert printed_cost < gap**2 / 8 and printed_error < gap / 2

    assert delta**2 * n_min > 2 and 8 / (delta**3 * n_min) < Fraction(1, 4)
    squared_margin = ratio**2 * host_factor - (1 - sigma)**2
    expanded = (
        delta / 85 - (Fraction(14, 25) + Fraction(144, 289)) * delta**2
        + (9 - delta) * delta**3 / 25
    )
    assert squared_margin == expanded and squared_margin > delta / 85 - 2 * delta**2 > 0

    # Apply the actual floor and ceiling at the endpoint, including a
    # potentially nonsquare host, and check the survivor estimate there.
    host = floor(n_min / host_factor)
    assert n_min <= host <= 2 * n_min
    mean = (1 - delta) * host
    variance = host * delta * (1 - delta)
    assert mean - n_min > delta**2 * n_min / 2
    assert variance / (mean - n_min)**2 < Fraction(1, 4)
    seed_squared = (1 - sigma)**2 * host
    seed_size = ceil_sqrt(seed_squared)
    assert (seed_size - 1)**2 < seed_squared <= seed_size**2
    assert seed_squared < ratio**2 * n_min

    print(f"K={coefficient}  delta={delta}  sigma={sigma}  g={gap}  coefficient={ratio}")
    print(f"  N >= 2^{common_exponent}, e_m < g/64, B_m + P_m/m < g^2/512")
    print(f"  N >= 2^{threshold_exponent}, both failure probabilities < 1/4")
    print(f"  exact squared threshold margin = {squared_margin}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run the verifier with Python assertions enabled.")
    verify_row(96, Fraction(1, 100), 10**14, Fraction(1199, 1200), 362)
    verify_row(3600, Fraction(1, 1001), 10**5, Fraction(44999, 45000), 512)
