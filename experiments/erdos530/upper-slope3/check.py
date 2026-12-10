"""Exact endpoint, packing, entropy and deletion checks for the seven finite rows.

Same as ../upper-slope2/check.py except: the radius step is 1/240 (STRIDE = 1 in
certificate.py), which changes delta and q, and a seventh row reaches c = 0.9298.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import ceil, floor
from pathlib import Path
from runpy import run_path

from certificate import (BETA, DEPTH, DIAGONAL, MESH, MIN_LENGTH, PAY, PAY_UNIT,
                         STRIDE, WEIGHT_UNIT, WIDTH, broad_height)


threshold = run_path(str(Path(__file__).resolve().parents[1] / "upper-slope-threshold" / "check.py"))
root_hi = threshold["root_hi"]
log_hi = threshold["log_hi"]
record = threshold["record"]

R_MIN = F(MIN_LENGTH, MESH)
RHO = F(STRIDE, 2*MESH)
DELTA = (BETA - RHO**2/R_MIN)/2
Q = 1 - DELTA
PEAK = F(MESH*DIAGONAL, WEIGHT_UNIT) + broad_height(0)
A, C = F(19, 10), F(33, 32)
XI = F(1, 128)
SPLIT = F(5, 6)

# Exponent of m0, first and final levels, width slack, target increment, coefficient.
ROWS = (
    (107, 17 << 24, 1 << 17, ".00107", ".0094", ".94"),
    (116, 17 << 27, 31 << 14, ".00071", ".0047", ".935"),
    (136, 27 << 33, 17 << 19, ".000213", ".001065", ".931"),
    (166, 27 << 43, 9 << 26, ".0000298", ".000141", ".93"),
    (172, 27 << 45, 1 << 30, ".000012", ".0001", ".9299"),
    (180, 17 << 48, 1 << 32, ".0000125", ".000057", ".92985"),
    (204, 17 << 56, 1 << 37, ".00000312", ".000013", ".9298"),
)


def counting_lower(x, b):
    """Lower bound in the global counting test when x is at least the supplied value."""
    return x*x + b*(2*x - F(5, 2)*(1+XI-x))


def finite(b, first, level, eta, gamma, coeff):
    m = 1 << b
    inv = F(1, m)
    bits = b + 64
    inv_sqrt = root_hi(inv, 2, bits)
    target = Q + gamma
    assert m >= 4096 and target+inv <= F(9, 10)
    log_m = log_hi(m)
    p = root_hi(24576*2*log_m*inv, 3, bits)
    assert p < 1 and b*threshold["small_log_bounds"](F(2))[0] > 5
    assert first >= 12 and first**2 <= 2*m and 1+inv <= C
    assert F(9, 10) + 1 + inv <= 2 and 39*2**3 <= 18**2 and 4*C <= 9
    f1 = F(12*193, first)
    assert target-f1 >= F(43, 50) and f1 <= 193
    first_error = (32*C*C*inv_sqrt/3 + 2*C*first*(601*inv + 6*inv_sqrt)
                   + 96*18*root_hi(first*inv, 2, bits) + (400*first**3+1)*inv)
    assert first_error < XI**2

    assert level >= 1024 and 1024*level**2 <= A*m and 39*A**3 <= 17**2
    assert record(level, F(0)) < F(3, level) and target-F(3, level) >= F(17, 20)
    f = record(level, F(17, 20))
    j = 32*level**2 + 8*level
    assert F(16, 15)*C*j <= 36*level**2 and 0 < f <= A
    u = (F(1024, 6)*C*C*j/level + 24*C*level**2)*inv_sqrt
    v = 2*C*level*(1+300*j)*inv
    w = 96*17*root_hi(level*inv, 2, bits) + (208*1024*A*level**3+C)*inv
    omega = A*(1+8*1024*level**3)*inv
    radius = 2*DELTA/eta+RHO
    assert 0 < eta <= F(1, 32) and target-f >= Q+eta
    assert omega <= eta**2/4 and 1+eta/2 <= C and 128*radius <= m
    assert 1+RHO+F(1, 128) <= C and u+v+w < XI**2
    width_error = PEAK*(u*root_hi(1/R_MIN, 2, bits) + v + w*radius)
    assert width_error < 2*(1-RHO)*eta

    cost = ((2*p+inv)*2*log_m + f1*(1+log_hi(F(first, 12)))
            + f*(1+log_hi(A/f)) + (2*log_m+threshold["LOG2_HI"])*inv)
    z = target-f-Q*(1+eta)
    rate = z*z/(2*Q*DELTA*(1+eta))
    assert z > 0 and cost < rate and target**2 <= coeff**2*Q
    cutoff = ceil(Q*m*m)
    assert (cutoff-1)//Q < m*m <= cutoff//Q <= 2*cutoff
    print(f"N >= ceil(q 2^{2*b}), c={coeff}, width/allowance < "
          f"{floor(1000*width_error/(2*(1-RHO)*eta))+1}/1000, "
          f"log count/rate < {floor(1000*cost/rate)+1}/1000")


def fixtures():
    # A self-inverse group with three repeated cross-distances, and internal
    # seed distances also used by its isometric copy.
    seed = {1, 4, 10, 18}
    matched = {1, 4, 10}
    group = {60-x for x in matched}
    by_distance = defaultdict(list)
    half_weight = matched | group  # these points have weight 1/sqrt(2)
    for a, b in combinations(sorted(seed | group), 2):
        by_distance[b-a].append((a in half_weight)+(b in half_weight))
    assert all(len(weights) == 1 or weights == [2, 2] for weights in by_distance.values())
    cross = Counter(abs(x-a) for x in group for a in seed)
    assert sum(count == 2 for count in cross.values()) == 3
    assert len(seed-matched) + F(len(half_weight), 2) == len(seed)

    # Integrate the two directed rows independently, splitting at every jump
    # of the source nodes and of the image phase. Coordinates here are mesh units.
    x, z = F(73, 13), F(219, 7)
    for sign, shift in ((1, F(131, 3)), (-1, F(1211, 9))):
        partner_x, partner_z = sign*z+shift, sign*x+shift
        first = mean_row(x, z, sign, shift)
        second = mean_row(partner_x, partner_z, sign, -sign*shift)
        distance = abs(x-z)
        r = floor(distance)
        remainder = distance-r
        height = (1-remainder)*broad_height(r) + remainder*broad_height(r+1)
        assert first+second == 2*height


def mean_row(x, z, sign, shift):
    points = sorted({F(0), F(1), (-x) % 1, (-z) % 1, (sign*shift) % 1})
    expectation = F(0)
    for lo, hi in zip(points, points[1:]):
        phase = (lo+hi)/2
        image_phase = (sign*phase-shift) % 1
        assert (sign*image_phase+sign*shift) % 1 == phase
        i, j = floor(x+phase), floor(z+phase)
        target_i = floor(sign*x+shift+image_phase)
        target_j = floor(sign*z+shift+image_phase)
        assert target_i-sign*i == target_j-sign*j
        r = abs(j-i)
        assert 0 < r < WIDTH and 0 <= target_j <= MIN_LENGTH
        own = int(PAY[r, min(i, MIN_LENGTH-i, DEPTH)])
        other = int(PAY[r, min(target_j, MIN_LENGTH-target_j, DEPTH)])
        expectation += (hi-lo)*(broad_height(r) + F(own-other, PAY_UNIT))
    return expectation


def check():
    assert threshold["small_log_bounds"](F(2))[1] < threshold["LOG2_HI"]
    assert STRIDE == 1 and RHO == F(1, 480)
    assert Q == F(11950873, 13824000) and 1/DELTA == F(13824000, 1873127) < F(216000, 29243)
    assert F(".92978589")**2 < Q < F(".92978590")**2
    assert 1/DELTA < F(73802, 10000)
    assert R_MIN == 1/SPLIT and MIN_LENGTH % STRIDE == 0
    check_global_count()
    assert (Q-F(1, 1024))**2 > (1+F(1, 16)-Q**2/2+F(1, 4096))*(1+F(9, 10*12))
    fixtures()
    for b, first, level, eta, gamma, coeff in ROWS:
        finite(b, first, level, F(eta), F(gamma), F(coeff))


def check_global_count():
    assert F(7, 5)**2 < 2 and 0 < DELTA < 1
    assert counting_lower(F(43, 50), 1) > 2+XI**2
    assert 2*Q - F(5, 2)*(1+XI-Q) > 0
    assert DELTA**2 - F(9, 2)*DELTA < 0
    for b in (SPLIT, F(1)):
        assert counting_lower(1-DELTA*b, b) > 2+XI**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check()
