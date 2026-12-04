"""Exact checks for the Erdős #530 deletion estimates. Python 3.10+."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
K135 = Q(359, 10)
MIN_DEFICIT = Q(4, 10**6)


def sqrt_bracket(value):
    """Rational endpoints enclosing the square root."""
    scale = 10**18
    below = isqrt(value.numerator * scale**2 // value.denominator)
    return Q(below, scale), Q(below + 1, scale)


def check_optimum():
    root_lo, root_hi = sqrt_bracket(Q(2))
    assert Q("0.08578643") < Q(3, 2) - root_hi
    assert Q(3, 2) - root_lo < Q("0.08578644")

    # Isolate the unique critical point of the old coefficient.
    k = K135
    lo, hi = Q(0), Q(1, 2)
    for _ in range(80):
        delta = (lo + hi) / 2
        derivative_sign = k * (k - 1) * delta**2 + (2 * k + 1) * delta - 1
        if derivative_sign < 0:
            lo = delta
        else:
            hi = delta
    sigma_lo = lo / (1 + k * lo)
    sigma_hi = hi / (1 + k * hi)
    keep_root_lo, _ = sqrt_bracket(1 - hi)
    _, keep_root_hi = sqrt_bracket(1 - lo)
    unrestricted_lo = 1 - (1 - sigma_lo) / keep_root_lo
    unrestricted_hi = 1 - (1 - sigma_hi) / keep_root_hi
    assert Q("0.00238672") < unrestricted_lo <= unrestricted_hi < Q("0.00238673")
    assert 2 * unrestricted_hi < Q(1, 200)

    sigma = Q(1, 135)
    width = k * sigma
    q_lo, q_hi = sqrt_bracket(1 - sigma / (1 - width))
    assert Q("0.00236114") < 1 - (1 - sigma) / q_lo
    assert 1 - (1 - sigma) / q_hi < Q("0.00236115") < Q(1, 422)
    print("Old optimum: 0.08578643 < limiting scaled saving < 0.08578644.")
    print("K=35.9: unrestricted saving in (0.00238672, 0.00238673),"
          " certified-row ceiling in (0.00236114, 0.00236115).")


def check_graph_examples():
    """Compute every induced cover number on all five-vertex graphs."""
    n = 5
    edges = [1 << i | 1 << j for i, j in combinations(range(n), 2)]
    full = (1 << n) - 1
    for graph in range(1 << len(edges)):
        present = [e for i, e in enumerate(edges) if graph & (1 << i)]
        cover = [0] * (1 << n)
        for mask in range(1, full + 1):
            edge = next((e for e in present if mask & e == e), 0)
            if edge:
                end = edge & -edge
                cover[mask] = 1 + min(cover[mask ^ end], cover[mask ^ (edge ^ end)])
            pivotal = sum(cover[mask] - cover[mask ^ (1 << i)]
                          for i in range(n) if mask & (1 << i))
            assert pivotal <= 2 * cover[mask]
        for q in (Q(1, 4), Q(2, 3), Q(99, 100)):
            weights = [q**s * (1 - q)**(n - s) for s in range(n + 1)]
            expected = sum(t * weights[mask.bit_count()] for mask, t in enumerate(cover))
            assert expected >= q**2 * cover[full]
            if len(present) == cover[full]:
                # Equality includes each matching with its isolated vertices.
                assert expected == q**2 * cover[full]
    print("Checked induced covers on all 1,024 labeled five-vertex graphs.")


def check_signed_windows(seed, differences, host_size):
    """Integrate the squared window count directly between successive jumps."""
    locations = [Q(2 * v - 1, 2 * host_size) for v in seed]
    for width in (Q(1, 8), Q(5, 16), Q(3, 4)):
        breaks = sorted(set(locations) | {v - width for v in locations})
        integral = Q(0)
        for lo, hi in zip(breaks, breaks[1:]):
            t = (lo + hi) / 2
            count = sum(t <= v <= t + width for v in locations)
            integral += (hi - lo) * count**2 / (host_size * width**2)
        actual, signed = Q(0), Q(0)
        for d in range(1, host_size):
            tent = max(0, 1 - d / (host_size * width))
            actual += differences[d] * tent
            signed += (1 - differences[d]) * tent
        assert integral == (len(seed) + 2 * actual) / (host_size * width)
        assert signed / host_size <= Q(len(seed), 2 * host_size) + width * (1 - integral) / 2


def check_additive_counts():
    """Test the signed count before the power bounds, including repeated differences."""
    host = tuple(range(1, 9))
    distances = range(1, len(host))
    plus = [max(0, 8 - d) for d in range(8)]
    minus = [2 * max(0, 5 - d) for d in range(8)]

    def score(weight):
        return min(j - 1 + Q(weight, j) for j in range(1, weight + 2))

    gp, gm = [score(w) for w in plus], [score(w) for w in minus]
    gmax = max(gp[0], gm[0])
    quadruples = [v for v in combinations(host, 4) if v[0] + v[3] == v[1] + v[2]]
    cases = 0
    negative_cost_seen = False
    for mask in range(1 << len(host)):
        seed = [v for i, v in enumerate(host) if mask & (1 << i)]
        outside = sorted(set(host).difference(seed))
        differences = Counter(b - a for a, b in combinations(seed, 2))
        check_signed_windows(seed, differences, len(host))
        sums = Counter(a + b for a in seed for b in seed)
        triples = Counter(a + b - c for a in seed for b in seed for c in seed)
        # Test the neighbor charges with a graph having an independent seed.
        edges = {(x, y) for x in outside for y in seed if (x + 2 * y) % 3 == 0}
        free = sum(len(set(quad).intersection(outside)) == 1
                   and all(x not in quad or y not in quad for x, y in edges)
                   for quad in quadruples)
        diagonal = sum(2 * a - c in outside for a in seed for c in seed)
        neighbors = sum(2 * differences[abs(x - y)] + sums[x + y] for x, y in edges)
        assert sum(triples[x] for x in outside) <= diagonal + 2 * free + neighbors

        excess = {d: max(0, differences[d] - 1) for d in distances}
        signed_cost = sum((plus[d] + minus[d]) * (1 - differences[d]) for d in distances)
        negative_cost_seen |= signed_cost < 0
        repeat_cost = sum((plus[d] + minus[d]) * excess[d] for d in distances)
        local = {x: sum(gp[a - x] if a > x else gm[x - a] for a in seed) for x in outside}
        for size in range(len(outside) + 1):
            for subset in combinations(outside, size):
                collision_excess = 2 * sum(excess[y - x] for x, y in combinations(subset, 2))
                budget = (size * (size - 1) + signed_cost + repeat_cost + collision_excess
                          + gmax * sum(triples[x] for x in subset))
                assert sum(local[x] for x in subset) <= budget
                cases += 1
    assert negative_cost_seen and cases == 3**len(host)
    print(f"Checked {cases:,} disjoint seed/test-set pairs in [8] and all 768 signed windows.")


def check_small_threshold():
    sigma = Q(1, 135)
    a = 1 + K135 * sigma
    delta, z = Q("0.010072"), Q("0.0000042")
    q = 1 - delta
    gap = delta * (1 - q * (a - 1)) - sigma
    m0 = 2**181
    log2_hi = Q(7, 10)
    assert 1 + log2_hi + log2_hi**2 / 2 + log2_hi**3 / 6 > 2
    assert m0 * sigma**2 >= 10**14 and 1 < a < 2
    assert (Q(3240000) / sigma) < (2**11)**3
    assert 2 * 181 * log2_hi < 256 and 256**4 < (2**11)**3
    assert (2**60)**3 < m0
    assert Q(3, 2)**8 * (2**22)**8 < m0
    assert Q(19, 16)**4 * (2**45)**4 < m0
    error = Q(104, 3 * 2**22) + Q(64, 2**45)
    cover = Q(2 * 2**11 * 2**11, 2**60) + Q(256, m0)
    graphs = 96 * 181 * log2_hi * Q(16, 19 * 2**45)
    mode_cost = 3 * 181 * log2_hi / m0
    assert error + z < gap
    assert 0 < z / (2 * a * delta) <= 1
    assert cover + graphs + mode_cost < z**2 / (4 * a * delta)
    assert (1 - sigma)**2 < q * Q(421, 422)**2
    print("K=35.9, N >= 2^362: strict saving 1/422.")


def check_uniform_certificate():
    uniform = run_path(str(HERE.parent / "upper-large-deficit" / "check.py"))
    row = next(t for t in uniform["TESTS"] if t.uniform and t.inverse_deficit == 100)
    cutoff = Q(1, 100)
    uniform["check"](row, cutoff=cutoff)
    weights = list(map(Q, row.weights.split()))
    reverse, = map(Q, row.reverse_weight.split())
    c0 = sum(weights) * (1 + reverse)
    g_max = uniform["score"](max(sum(weights), sum(weights) * reverse))
    assert row.half_size == 48 and 19 < g_max <= 20 and c0 <= 120
    assert uniform["CUTOFF"] == Q(1, 10000) and uniform["HOST"] == 10**14
    assert uniform["SMOOTH"] == Q(1, 10**5) and uniform["VARIANCE_SLACK"] == Q(1, 1000)

    m0 = 2**256
    degree_power = Q(5, 32)
    edge_free_power = 1 + 3 * degree_power
    energy_power = 2 + degree_power
    mixed_power = (energy_power + edge_free_power) / 2
    assert edge_free_power == Q(47, 32) < Q(7, 4)
    assert energy_power == Q(69, 32) and mixed_power == Q(29, 16)
    assert (1 + energy_power) / 2 == Q(101, 64) < mixed_power
    assert 256 * (2 - edge_free_power) == 136 and 256 * (2 - mixed_power) == 48
    assert 256 * degree_power == 40
    assert m0 * MIN_DEFICIT**2 >= uniform["HOST"]
    excess = Q(1, m0) + Q(100, 2**136)
    eps2 = uniform["SMOOTH"]**2
    assert excess <= Q(1, 10000) * eps2 * MIN_DEFICIT**2
    assert eps2 + Q(1, 10000) + eps2 / 10000 < uniform["VARIANCE_SLACK"]

    # Constants for differences, repeated summands, and triples at graph neighbors.
    assert 16 + 3 * 2**2 * 4 // 2 == 40
    assert 2 + 4 + 6 * 40 == 246
    assert 4 + 2 * 246 == 496
    assert 2 * 496 < 32**2
    assert 4 * 16 * 100 == 80**2 and 4 * 8 * 32 == 32**2
    assert 4 * 246 * 100 < 320**2
    assert 32 + 24 * 16 + 5 * 8 + 80 + 32 == 568
    assert 568 * g_max + 320 + 50 * c0 <= 18000
    assert Q(18000, 2**48) < row.half_size * cutoff * 19 * MIN_DEFICIT**2
    print("Uniform R=100 certificate transfers to the refined graphs for m >= 2^256.")


def check_large_thresholds():
    m0 = 2**256
    fingerprints = Q(64, 2**40)
    alpha_error = Q(52, 2**32)
    assert fingerprints + alpha_error < Q(1, 10**7)
    log_m_hi = 256 * Q(7, 10)
    assert 2 * log_m_hi < 360 and 360**4 < (2**12)**3
    assert 1 + Q(5, 16) * log_m_hi == 57 and 3 * log_m_hi < 540
    cover = Q(2 * 2**11 * 2**12, 2**85) + Q(360, m0)
    graphs = Q(24 * 57, 2**40)
    rows = ((135, K135, 270, Q("0.0000135"), Q("0.000009")),
            (100, Q(75, 2), 200, Q("0.000020"), Q("0.000011")),
            (100, 96, 200, Q("0.000020"), Q("0.000011")))
    for r, k, denominator, slack, z in rows:
        sigma = Q(1, r)
        delta = sigma + slack
        width = k * sigma
        assert m0 * sigma**2 >= 10**14 and Q(3240000) / sigma < (2**11)**3
        assert 0 < MIN_DEFICIT < sigma and 0 < width < 1
        assert 98 * delta < 1
        assert MIN_DEFICIT + fingerprints + alpha_error + z < delta - sigma
        assert fingerprints + z < delta * (1 - 2 * sigma - width)
        assert 0 < z / (4 * delta) <= 1
        assert cover + graphs + Q(540, m0) < z**2 / (8 * delta)
        ratio = 1 - Q(1, denominator)
        assert (1 - sigma)**2 < (1 - delta) * ratio**2
        print(f"K={k}, N >= 2^512: strict saving 1/{denominator}.")
    assert Q(1, 200) > Q(2, 428)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the certificate with Python assertions enabled.")
    check_optimum()
    check_graph_examples()
    check_additive_counts()
    check_small_threshold()
    check_uniform_certificate()
    check_large_thresholds()
