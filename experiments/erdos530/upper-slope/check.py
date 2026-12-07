"""Rational checks for the cover, slope, finite thresholds and lifted-fibre obstruction."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import ceil
from pathlib import Path
from runpy import run_path

from grid import A, B, BETA, DEN, MESH, SPAN, STRIDE


RADIUS_ERROR = F(STRIDE, 2*MESH)
DELTA = (BETA - RADIUS_ERROR**2)/2
SLOPE = 1 / DELTA
Q = 1 - DELTA
PEAK = F(MESH * (A*SPAN**2 + B*SPAN), DEN)


def outer(w, log_M):
    # w=m^(1/16), where m is the lowest square-root host size in this row.
    m = w**16
    assert 2 / w**2 <= F(4, 5)  # h <= (4/5)m
    assert 2/w**4 + 1/w**18 + 4*log_M/w**14 <= 2
    assert 72/w**2 <= F(1, 20)
    assert 16 <= w**4  # 2 |B'| J <= H_1^2
    assert w**4 >= 12 and 4*w**8 <= 6*w**18
    assert 39*6**3*2 <= 160**2
    bad = 256/w**4 + 8*(601/w**12 + 8/w**2) + 48*160/w**3 + 100*48/w**2
    assert bad < F(1, 4) and 3*F(3, 4) == 2 + F(1, 4)
    assert ceil(F(4, 5)*m) <= m
    return bad


def finite(exponent, gamma, coefficient):
    assert exponent % 16 == 0
    w = F(2**(exponent//16))
    m = w**16
    log2_upper = F(7, 10)
    assert 1 + log2_upper + log2_upper**2/2 + log2_upper**3/6 > 2
    log_M = 2 * exponent * log2_upper
    discard = outer(w, log_M)
    eta, target = gamma/4, Q+gamma
    assert F(4, 5) <= Q < target <= 1 - 1/m
    assert (target / coefficient)**2 <= Q and 0 < eta < F(1, 4)
    assert w**2 >= 12 and 4*w**4 <= m
    f = 48/w**2
    assert target-f >= Q+eta and f <= gamma/4
    window = 4/m + 256/w**10
    assert window <= eta**2/4
    assert 48 <= w**4 and 39*4**3*2 <= 80**2
    radius = 2/(SLOPE*eta) + RADIUS_ERROR
    assert 1 <= radius and 2*radius <= m
    constant = PEAK*1536/w**4
    linear = PEAK*8*(1/w**14 + 3600/w**10 + 8/w**2)
    quadratic = PEAK*(7680/w**7 + 6656/w**10 + 2/m)
    endpoint_ratios = []
    for r in (1, radius):
        error = constant + linear*r + quadratic*r**2
        allowance = 2*eta*(1-RADIUS_ERROR)*r
        assert error < allowance
        endpoint_ratios.append(error/allowance)
    log_cost = (122 + F(105, 8)*log_M)/w**2 + (4/m + 4*log_M/w**12)*log_M
    z = target - f - Q*(1+eta)
    rate = z**2 / (2*Q*DELTA*(1+eta))
    assert z >= gamma/2 and log_cost < rate
    assert m**2 <= (m**2) // Q <= 2*m**2
    print(f"N >= 2^{2*exponent}: c={coefficient}, "
          f"outer discarded/m^2 < {int(10**6*discard)+1}/10^6, "
          f"grid error/allowance < {int(1000*max(endpoint_ratios))+1}/1000, "
          f"log cost/rate < {int(1000*log_cost/rate)+1}/1000")


def check_three_representatives():
    """Replay the rule-4 queries on full and partial threefold Singer lifts."""
    source = Path(__file__).resolve().parents[1] / "check.py"
    singer_checks = run_path(str(source))
    modulus, residues = singer_checks["singer"](11)
    assert singer_checks["is_sidon_mod"](residues, modulus)
    level = 4
    for length in (5*modulus//2, 3*modulus):
        extra = length % modulus
        mean = F(len(residues)*extra, modulus)
        translations = [[1 + (r+t) % modulus for r in residues] for t in range(modulus)]
        base = min(translations, key=lambda row: abs(sum(x <= extra for x in row) - mean))
        vertices = sorted(v for x in base for v in range(x, length+1, modulus))
        assert abs(len(vertices) - F(len(base)*length, modulus)) <= 1
        assert max(Counter(v % modulus for v in vertices).values()) == 3
        active = {quad for quad in combinations(vertices, 4)
                  if quad[0]+quad[3] == quad[1]+quad[2]}
        assert all(sorted(Counter(v % modulus for v in quad).values()) == [2, 2]
                   for quad in active)
        edges = set()
        while True:
            counts = Counter(pair for quad in active for pair in combinations(quad, 2))
            queries = [pair for pair, count in counts.items() if count >= level**2]
            if not queries:
                break
            assert all((y-x) % modulus == 0 for x, y in queries)
            edge = min(queries)
            edges.add(edge)
            active = {quad for quad in active if not all(v in quad for v in edge)}
        assert edges and all(sum(v in pair for pair in edges) < level for v in vertices)
        assert all(sum(v in quad for quad in active) < level**3 for v in vertices)
        assert all(x not in base or y not in base for x, y in edges)
        print(f"Singer lift M={length}, |C|={len(vertices)}, {len(edges)} within-fibre edges")


def floor_check():
    # The larger root of (s-1)^2=s, and the corresponding coefficient.
    lo, hi = F('2.61803398'), F('2.61803400')
    assert 1 < lo < hi and (lo-1)**2 < lo and (hi-1)**2 > hi
    assert F('0.7861513')**2 < 1-1/lo < 1-1/hi < F('0.7861514')**2
    print("lifted-fibre slope floor in (2.61803398, 2.61803400)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    assert 0 < DELTA < F(1, 2) and 0 < RADIUS_ERROR < F(1, 2)
    assert MESH % STRIDE == 0 and 2*DELTA == BETA - RADIUS_ERROR**2
    assert SLOPE == F(256000, 31099) < F(33, 4) and Q == F(224901, 256000)
    assert F('0.93729372')**2 < Q < F('0.93729373')**2
    print(f"s={SLOPE}, q={Q}, radius error <= {RADIUS_ERROR}, W(0)={PEAK}")
    finite(192, F('0.011'), F('0.95'))
    finite(224, F('0.0025'), F('0.94'))
    finite(256, F('0.00065'), F('0.938'))
    finite(384, F('0.0000058'), F('0.9373'))
    floor_check()
    check_three_representatives()
