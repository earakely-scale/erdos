"""Exact checks of finite rows for the four-fifths split (upper-slope-floor §2.1).

The split at b = 4/5 uses the energy certificate at gain BETA = 2721/10000 from n = 300
(R_min = 5/4) and the counting lemma with xi = 1/1024 on 4/5 <= b <= 1.  The radius mesh is
STRIDE/240 (rho = STRIDE/480): STRIDE = 1 is §2.1's q = 2488181/2880000, STRIDE = 2 uses only
even lengths.  `finite` is slope3's `finite` (../upper-slope3/check.py) with these constants and
with Gap93's first-record fraction f1 = 18*193/L1 (Lean's Gap103 lemmas need 18 <= rho L1, see
ErdosSwarm/Erdos530Gap93/PLAN.md) in place of 12*193/L1.  Stdlib only; run with assertions.
"""

from decimal import Decimal, getcontext
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
threshold = run_path(str(HERE.parent / "upper-slope-threshold" / "check.py"))
root_hi, log_hi, record = threshold["root_hi"], threshold["log_hi"], threshold["record"]

BETA = F(2721, 10000)
MESH, MIN_LENGTH = 240, 300
R_MIN = F(MIN_LENGTH, MESH)
SPLIT = 1 / R_MIN
A, C = F(19, 10), F(33, 32)
XI = F(1, 1024)
# Peak of W: MESH * DIAGONAL / WEIGHT_UNIT + broad_height(0), the five slope2/slope3 tents.
TENTS = ((42, 54), (108, 99), (132, 89), (156, 332), (192, 163))
PEAK = F(MESH * 287, 1024) + MESH * sum(F(w * k, 1024 * k * k) for k, w in TENTS)


def constants(stride):
    rho = F(stride, 2 * MESH)
    delta = (BETA - rho**2 / R_MIN) / 2
    return rho, delta, 1 - delta


def counting_lower(x, b):
    return x * x + b * (2 * x - F(5, 2) * (1 + XI - x))


def check_global_count(delta, q):
    """slope3's check_global_count at the 4/5 split: the margin at x = 1 - delta b is concave
    in b (leading coefficient delta^2 - 9 delta/2 < 0), so its two endpoints bound it."""
    assert F(7, 5)**2 < 2 and 0 < delta < 1
    assert counting_lower(F(43, 50), 1) > 2 + XI**2
    assert 2 * q - F(5, 2) * (1 + XI - q) > 0
    assert delta**2 - F(9, 2) * delta < 0
    for b in (SPLIT, F(1)):
        assert counting_lower(1 - delta * b, b) > 2 + XI**2


def finite(stride, b, first, level, eta, gamma, coeff, quiet=False):
    rho, delta, q = constants(stride)
    m = 1 << b
    inv = F(1, m)
    bits = b + 64
    inv_sqrt = root_hi(inv, 2, bits)
    target = q + gamma
    assert m >= 4096 and target + inv <= F(9, 10)
    log_m = log_hi(m)
    p = root_hi(24576 * 2 * log_m * inv, 3, bits)
    assert p < 1 and b * threshold["small_log_bounds"](F(2))[0] > 5
    assert first >= 18 and first**2 <= 2 * m and 1 + inv <= C
    assert F(9, 10) + 1 + inv <= 2 and 39 * 2**3 <= 18**2 and 4 * C <= 9
    f1 = F(18 * 193, first)
    assert target - f1 >= F(43, 50) and f1 <= 193
    first_error = (32 * C * C * inv_sqrt / 3 + 2 * C * first * (601 * inv + 6 * inv_sqrt)
                   + 96 * 18 * root_hi(first * inv, 2, bits) + (400 * first**3 + 1) * inv)
    assert first_error < XI**2, "first_error"

    assert level >= 1024 and 1024 * level**2 <= A * m and 39 * A**3 <= 17**2
    assert record(level, F(0)) < F(3, level) and target - F(3, level) >= F(17, 20)
    f = record(level, F(17, 20))
    j = 32 * level**2 + 8 * level
    assert F(16, 15) * C * j <= 36 * level**2 and 0 < f <= A
    u = (F(1024, 6) * C * C * j / level + 24 * C * level**2) * inv_sqrt
    v = 2 * C * level * (1 + 300 * j) * inv
    w = 96 * 17 * root_hi(level * inv, 2, bits) + (208 * 1024 * A * level**3 + C) * inv
    omega = A * (1 + 8 * 1024 * level**3) * inv
    radius = 2 * delta / eta + rho
    assert 0 < eta <= F(1, 32) and target - f >= q + eta, "target - f"
    assert omega <= eta**2 / 4 and 1 + eta / 2 <= C and 128 * radius <= m
    assert 1 + rho + F(1, 128) <= C and u + v + w < XI**2, "u+v+w"
    width_error = PEAK * (u * root_hi(1 / R_MIN, 2, bits) + v + w * radius)
    assert width_error < 2 * (1 - rho) * eta, "width"

    cost = ((2 * p + inv) * 2 * log_m + f1 * (1 + log_hi(F(first, 18)))
            + f * (1 + log_hi(A / f)) + (2 * log_m + threshold["LOG2_HI"]) * inv)
    z = target - f - q * (1 + eta)
    rate = z * z / (2 * q * delta * (1 + eta))
    assert z > 0 and cost < rate, "rate"
    assert target**2 <= coeff**2 * q, "coefficient"
    cutoff = ceil(q * m * m)
    assert (cutoff - 1) // q < m * m <= cutoff // q <= 2 * cutoff
    if not quiet:
        print(f"stride {stride}: N >= 2^{2*b}, c={coeff}, L1={first}, L={level}, eta={eta}, "
              f"gamma={gamma}; width/allowance < "
              f"{floor(1000*width_error/(2*(1-rho)*eta))+1}/1000, "
              f"log count/rate < {floor(1000*cost/rate)+1}/1000")
    return width_error / (2 * (1 - rho) * eta), cost / rate


# stride, exponent b of m0 = 2^b, L1, L, eta, gamma, coefficient c.  The plan's row is the
# first (Plan.lean); the others show where c = 0.9295 and stride 1 stand.
ROWS = (
    (2, 240, 17 << 64, 1 << 44, F(2, 10**7), F(2, 10**6), F(929495, 10**6)),
    (1, 240, 17 << 64, 1 << 44, F(2, 10**7), F(2, 10**6), F(929495, 10**6)),
    (2, 216, 17 << 56, 1 << 39, F(8, 10**7), F(5, 10**6), F(9295, 10**4)),
    (2, 226, 17 << 60, 1 << 41, F(5, 10**7), F(4, 10**6), F(9295, 10**4)),
)
TILT, RATE = 1 + F(1, 64000), F(1, 10**11)


def check():
    for stride in (1, 2):
        rho, delta, q = constants(stride)
        check_global_count(delta, q)
        print(f"stride {stride}: rho = {rho}, delta = {delta}, q = {q}, "
              f"sqrt(q) ~ {float(q) ** 0.5:.10f}")
    rho, delta, q = constants(1)
    assert q == F(2488181, 2880000) and F(".92949004")**2 < q < F(".92949005")**2
    for row in ROWS:
        finite(*row)
    # The plan's row: count < RATE (exact) and RATE < tilt exponent at TILT (60 digits).
    stride, b, first, level, eta, gamma, coeff = ROWS[0]
    width, ratio = finite(*ROWS[0], quiet=True)
    rho, delta, q = constants(stride)
    z = q + gamma - record(level, F(17, 20)) - q * (1 + eta)
    count = ratio * z * z / (2 * q * delta * (1 + eta))
    assert count < F(277, 10**14) < RATE
    exponent = tilt_exponent(stride, gamma, level, eta, TILT)
    assert exponent > Decimal(142026) / Decimal(10**16) > Decimal(RATE.numerator) / Decimal(
        RATE.denominator)
    assert (coeff - F(9295, 10**4)) < 0 and q < coeff**2
    print(f"plan row: count < 2.77e-12 < rate = 1e-11 < tilt exponent {exponent:.6e} "
          f"at y = {TILT}")



def tilt_exponent(stride, gamma, level, eta, y, digits=60):
    """(kappa - f) log y - (1 + eta) log(1 + q (y - 1)) per unit of m, in `digits`-digit decimals
    (T2's inequality; exploration until T2 proves it in Lean)."""
    getcontext().prec = digits
    rho, delta, q = constants(stride)
    f = record(level, F(17, 20))
    D = lambda x: Decimal(x.numerator) / Decimal(x.denominator)
    return D(q + gamma - f) * D(y).ln() - (1 + D(eta)) * (1 + D(q) * (D(y) - 1)).ln()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check()
