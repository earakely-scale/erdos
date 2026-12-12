"""Exact retention and finite-host certificates for Erdős #530. Run with Python 3."""

from fractions import Fraction as F


SLOPE = F(2880000, 391819)
C_LO = F("5.82842712474619")
C_HI = F("5.82842712474620")
SPLIT = F("0.908347480800")  # a rational near the intersection of the two bounds
OLD_Q = F("0.6866825553")
OLD_TARGET = F("0.7686876162")
Q = F("0.64040805176")
TARGET = F("0.7368510251")


def count_bound(x, c):
    return (2 + c * (1 - x)**2 - x*x) / (2*x)


def second_retention(q, x, t):
    """Minimizer over q <= a <= 1 of the conditional first moment."""
    return min(1, max(q, q*(x + t)/(2*x)))


def mean_bound(q, a, x, t):
    """Retain with probabilities q/a and then a."""
    return a*a*x + q*(1 - a)*(x + t)


def check_count_interval(q, lo, hi, ceiling, two_stage, depth=0):
    """For one fixed a the bound is convex in x, so both ends certify the interval."""
    mid = (lo + hi)/2
    a = second_retention(q, mid, count_bound(mid, C_HI)) if two_stage else q
    assert q <= a <= 1
    if all(mean_bound(q, a, x, count_bound(x, C_HI)) < ceiling
           for x in (lo, hi)):
        return 1
    assert depth < 40, f"uncertified interval [{lo}, {hi}]"
    return (check_count_interval(q, lo, mid, ceiling, two_stage, depth + 1)
            + check_count_interval(q, mid, hi, ceiling, two_stage, depth + 1))


def upper_certificate(q, lo, ceiling, two_stage=True):
    assert 0 < lo < SPLIT < 1 and SPLIT > 1 - 1/SLOPE
    pieces = check_count_interval(q, lo, SPLIT, ceiling, two_stage)
    # Beyond the split the slope contribution decreases all the way to the corner.
    assert (1 - q)*SLOPE > 1
    assert mean_bound(q, q, SPLIT, SLOPE*(1 - SPLIT)) < ceiling
    return pieces


def feasible_t(x):
    t = count_bound(x, C_LO)
    if x >= 1 - 1/SLOPE:
        t = min(t, SLOPE*(1 - x))
    assert t >= 0
    return t


def lower_certificate(rows, floor, two_stage):
    """One feasible boundary point works for a whole interval of retentions."""
    # For 0 < q <= 1/4 use x = .93 sqrt(q), t = 2x/q - x.
    # The polynomial below decreases on [0, .465]. This verifies t <= H(x).
    xmax = F(93, 200)
    assert xmax < 1 - 1/SLOPE and (1 + C_LO)*xmax < C_LO
    assert (1 + C_LO)*xmax**2 - 2*C_LO*xmax + 2 + C_LO > 4*F("0.93")**2
    assert F("0.93") > floor
    left = F(1, 4)
    for right, x in rows:
        assert left < right
        t = feasible_t(x)
        for q in (left, right):
            a = second_retention(q, x, t) if two_stage else q
            score = min(x, mean_bound(q, a, x, t))
            assert score**2 > floor**2*q
        left = right
    # At the corner (1,0) the required coefficient is at least sqrt(q).
    assert left < 1 and left > floor**2


def check_binding():
    assert 0 < C_LO - 3 and (C_LO - 3)**2 < 8 < (C_HI - 3)**2
    left, right = SPLIT, SPLIT + F(1, 10**12)
    assert SLOPE + (C_LO - 1)/2 - (C_HI + 2)/(2*(1 - 1/SLOPE)**2) > 0
    assert count_bound(left, C_HI) < SLOPE*(1 - left)
    assert count_bound(right, C_LO) > SLOPE*(1 - right)
    t_lo, t_hi = SLOPE*(1 - right), SLOPE*(1 - left)
    assert F("0.6736765069") < t_lo < t_hi < F("0.6736765071")

    q, k = F(103, 150), F(7687, 10000)
    for c in (C_LO, C_HI):
        gap = k - mean_bound(q, q, k, count_bound(k, c))
        assert F("0.0000206") < gap < F("0.0000207")
    for x, t in ((left, t_lo), (right, t_hi)):
        gap = k - mean_bound(q, q, x, t)
        assert F("0.0000228") < gap < F("0.0000229")
    assert k - q > F("0.082")

    # Both active one-stage witnesses and the two-stage interior witness.
    for q, k, x, stage in (
        (OLD_Q, OLD_TARGET, F("0.76868761608"), False),
        (OLD_Q, OLD_TARGET, SPLIT, False),
        (Q, TARGET, F("0.80937546873"), True),
        (Q, TARGET, SPLIT, True),
    ):
        t = feasible_t(x)
        a = second_retention(q, x, t) if stage else q
        assert 0 < k - min(x, mean_bound(q, a, x, t)) < F(2, 10**10)
    print("Counting and slope intersect at 0.908347480800 < x < 0.908347480801.")
    print("Published row has target gap (0.0000206, 0.0000207), intersection gap "
          "(0.0000228, 0.0000229), corner gap > 0.082.")


def check_limits():
    old_floor, old_upper = F("0.92762378"), F("0.92762379")
    lower_certificate((
        (F(".4"), F(".6")), (F(".55"), F(".7")),
        (OLD_Q, F(".76868761608")), (F(".864"), SPLIT),
    ), old_floor, two_stage=False)
    pieces = upper_certificate(OLD_Q, OLD_TARGET, OLD_TARGET, two_stage=False)
    assert OLD_TARGET**2 < OLD_Q*old_upper**2
    print(f"One-stage infimum in (0.92762378, 0.92762379) with {pieces} count interval.")

    floor, upper = F("0.92077029"), F("0.92077030")
    lower_certificate((
        (F(".4"), F(".6")), (F(".5"), F(".67")), (F(".57"), F(".734")),
        (F(".60"), F(".764")), (Q, F(".80937546873")), (F(".864"), SPLIT),
    ), floor, two_stage=True)
    pieces = upper_certificate(Q, F(".7"), TARGET)
    assert TARGET**2 < Q*upper**2
    print(f"Two-stage infimum in (0.92077029, 0.92077030) with {pieces} count intervals.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    from finite import check_finite
    from marginals import check_graphs, check_integral

    check_binding()
    check_limits()
    check_integral()
    check_graphs()
    check_finite()
