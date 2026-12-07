"""Exact finite thresholds for the two-pass proof in NOTES.md (Python 3.10+)."""

import argparse
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import ceil, isqrt


Q = F(23, 25)  # retention probability
DELTA = 1 - Q
SLOPE = 1 / DELTA
PEAK = F(25, 8)
GRID_MARGIN = F(1, 50)
ROUNDING_MARGIN = GRID_MARGIN - DELTA / 6
LOG2_UPPER = F(7, 10)
SCALE = 10**20
ROOT_LO = F(isqrt(Q.numerator * SCALE**2 // Q.denominator), SCALE)


@dataclass(frozen=True)
class Parameters:
    # m0=2^b, L2=2^level, eta=2^-precision. Section 3 fixes L1 and both heights.
    b: int
    level: int
    precision: int

    def halve_gap(self, j):
        # j.bit_length() = ceil(log2(j+1)), including j=0.
        extra = j.bit_length()
        return Parameters(self.b + 10*j + 4*extra, self.level + 2*j + extra, self.precision + j)


ROWS = (
    (F("0.96"), Parameters(171, 27, 13)),
    (F("0.9595"), Parameters(185, 30, 14)),
    (F("0.95917"), Parameters(253, 44, 20)),
    (F("0.95916631"), Parameters(349, 63, 30)),
    (F("0.9591663046627"), Parameters(512, 95, 45)),
)


def display(x):
    # Display only. All comparisons, including the ones printed, use fractions.
    with localcontext() as ctx:
        ctx.prec = 7
        return str(Decimal(x.numerator) / Decimal(x.denominator))


def incidence_coefficients(m, size, level, height, multiplicity):
    """Upper coefficients of the error in (2), valid from this m onward."""
    L, h = 2**level, 2**height
    assert L >= 12 and L**2 <= m
    assert 26 * multiplicity <= h**2
    root_m_lo = isqrt(m)
    root_L_hi = isqrt(L - 1) + 1
    constant = PEAK * 1521 * F(multiplicity, h**2)
    linear = PEAK * 13 * L * (F(1 + 300*multiplicity, m) + F(8*h, root_m_lo))
    quadratic = PEAK * (48 * 2**16 * F(root_L_hi, root_m_lo)
                        + F(size * (108*L**3 + 1), m))
    return constant, linear, quadratic


def error(coefficients, radius):
    constant, linear, quadratic = coefficients
    return constant + radius * (linear + radius * quadratic)


def record(size, level):
    fraction = F(12 * size, 2**level)
    # 12 >= 2^3 gives log(L/12) <= (level - 3) log 2.
    return fraction, fraction * (1 + (level - 3) * LOG2_UPPER)


def outer_cost(m, b):
    log_M = 2*b * LOG2_UPPER
    cube = 3240000 * log_M / (DELTA * m)
    assert 0 < cube < 1
    # Bound the cube root from above by a reciprocal power of two.
    p = F(1)
    while (p / 2)**3 >= cube:
        p /= 2
    assert cube <= p**3 and p < 1
    return (2*p + F(1, m)) * log_M, 3*b * LOG2_UPPER / m


def previous_parameters():
    """Evaluate the previous finite proof's choices at m=2^256."""
    m, L, H = 2**256, 2**30, 2**210
    J = 64 * isqrt(m) * isqrt(L)**3
    f = F(32*401, L)
    old_q = F(23, 24)**2
    old_delta = 1 - old_q
    z = F(1, 10000)
    tail = z**2 / (8*old_delta)
    outer, mode = outer_cost(m, 256)
    window = (1 + F(1, 10**7)) * (1 + F(10**7 * 401 * (1 + 8*L**3), m))
    old_mean = f + old_q * max(1 + (SLOPE*old_delta - 1)*DELTA,
                               1 + F(1, 10**6) + SLOPE*old_delta/1000)
    assert J == 2**179 and F(28*m*J, H**2) == 917504
    assert 2*1000*f > ROUNDING_MARGIN and f > tail
    assert window < (1 + F(1, 10**6))**2 and Q - old_mean > z
    assert outer + mode < tail
    print("Previous parameters at m=2^256")
    print(f"  heavy-map ratio 917504, record fraction {display(f)}, "
          f"record loss at R=1000 is {display(2000*f)}")
    print(f"  outer plus mode {display(outer+mode)}, conditional mean gap {display(Q-old_mean)}, "
          f"tail budget {display(tail)}")


def certify(coefficient, target, par):
    b = par.b
    m, L = 2**b, 2**par.level
    level1, height1, height2 = par.level + 18, 12, par.level + 11
    eta = F(1, 2**par.precision)
    radius_max = 3 / eta
    assert 0 < ROOT_LO and ROOT_LO**2 < Q < (ROOT_LO + F(1, SCALE))**2
    assert 1 + LOG2_UPPER + LOG2_UPPER**2/2 + LOG2_UPPER**3/6 > 2
    assert SLOPE == F(25, 2) and ROUNDING_MARGIN == F(1, 150)
    assert F(1, 2) < Q < target <= 1 - F(1, m) and target**2 <= coefficient**2 * Q
    assert b >= 14 and m >= 10**14 / DELTA**2 and 1 + 4800*DELTA <= 401
    assert 39 * 401**3 <= (2**16)**2
    assert 0 < eta <= F(1, 4) and SLOPE <= radius_max and 2*radius_max <= m

    f1, cost1 = record(401, level1)
    f2, cost2 = record(2, par.level)
    assert target - f1 >= Q and target - f2 >= Q + eta
    prepass = incidence_coefficients(m, 401, level1, height1, 2)
    first_error = error(prepass, SLOPE)
    assert first_error < GRID_MARGIN

    window = F(2 * (1 + 8*L**3), m)
    assert window <= eta**2/4
    second = incidence_coefficients(m, 2, par.level, height2, 3*L**2)
    last_error = error(second, radius_max)
    assert second[0] < ROUNDING_MARGIN
    assert last_error < ROUNDING_MARGIN + 2*eta*radius_max

    z = target - f2 - Q*(1 + eta)
    assert z > 0
    rate = z**2 / (2*Q*DELTA*(1 + eta))
    outer, mode = outer_cost(m, b)
    total = outer + cost1 + cost2 + mode
    assert total < rate

    threshold = ceil(Q * m**2)
    assert (threshold - 1) // Q < m**2 <= threshold // Q <= 2*threshold
    print(f"c={coefficient}, N >= ceil((23/25) 2^{2*b}), sufficient power 2^{2*b}")
    print(f"  levels {level1}, {par.level}, H/sqrt(m) = "
          f"2^{height1}, 2^{height2}, eta=2^-{par.precision}")
    print("  host size, integer target, level and heavy-map conditions pass")
    print(f"  record fractions f1={display(f1)}, f2={display(f2)}")
    print(f"  first-pass error / (1/50) = {display(first_error / GRID_MARGIN)}, "
          f"window error / (eta^2/4) = {display(window / (eta**2/4))}")
    print(f"  incidence error / margin at R=0 and R=3/eta = "
          f"{display(second[0] / ROUNDING_MARGIN)}, "
          f"{display(last_error / (ROUNDING_MARGIN + 2*eta*radius_max))}")
    print(f"  outer, record 1, record 2, mode = "
          f"{', '.join(display(v) for v in (outer, cost1, cost2, mode))}")
    print(f"  excess z={display(z)}, log cost={display(total)}, rate={display(rate)}, "
          f"cost/rate={display(total / rate)}")


def parameters_for(coefficient):
    """Use the dyadic corollary to give an explicit cutoff for any c > sqrt(Q)."""
    if coefficient <= 0 or coefficient**2 <= Q:
        raise ValueError("this certificate requires c > sqrt(23/25)")
    choices = []
    for base_coefficient, base in ROWS:
        gap = base_coefficient * ROOT_LO - Q
        j = 0
        while (Q + gap)**2 > coefficient**2 * Q:
            gap /= 2
            j += 1
        choices.append((base.halve_gap(j), Q + gap))
    return min(choices, key=lambda choice: choice[0].b)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coefficient", type=F, help="a fraction or a terminating decimal")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with Python assertions enabled")
    if args.coefficient is None:
        previous_parameters()
        for c, row in ROWS:
            certify(c, c * ROOT_LO, row)
    else:
        try:
            row, target = parameters_for(args.coefficient)
        except ValueError as exc:
            parser.error(str(exc))
        certify(args.coefficient, target, row)
