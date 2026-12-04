"""Exact constants and finite checks for the note on the repaired stability statement.

Standard library only.  The exhaustive search over all periods and multipliers for the
projected-progression alternative is in search_alt3.py (numpy); its output is search_alt3.log.

Run:  python3 -B experiments/erdos530/upper-structured-stability2/check.py
"""
import os
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "upper-structured-stability"))
from check import WITNESSES  # noqa: E402  (accepted coordinates, not copied)

DELETION = [Q(d, 100) for d in (55, 62, 30, 53, 62, 64, 28, 46)]


def sqrt_bounds(value):
    """Rational enclosure of the square root of a nonnegative rational."""
    scale = 10**12
    low = Q(isqrt(value.numerator * scale**2 // value.denominator), scale)
    high = low if low**2 == value else low + Q(1, scale)
    assert low**2 <= value <= high**2
    return low, high


def is_sidon(values):
    values = list(values)
    sums = {a + b for i, a in enumerate(values) for b in values[i:]}
    return len(set(values)) == len(values) and len(sums) == len(values) * (len(values) + 1) // 2


def check_constants():
    c = Q(3, 4)
    beta_lo, beta_hi = sqrt_bounds(c**2 / 2)          # k = ceil(beta * m)
    two_lo, two_hi = sqrt_bounds(Q(2))
    three_lo, three_hi = sqrt_bounds(Q(3))

    # Theorem E, construction: 3 p (p-1) <= M eventually, since 3 beta^2 < 1.
    assert 3 * c**2 / 2 == Q(27, 32) < 1
    # Coincidences of option residues for v > k^2/4: |j| <= M/v < 4/beta^2 < 15, so 29 * 3 = 87 values.
    assert 14 < 4 / (c**2 / 2) < 15
    removed = 29 * 3
    assert removed == 87
    # Alternative 2: k - 2 unused sites with at most four representations, and beta > 1/5.
    assert beta_lo > Q(1, 5)
    # Alternative 1, v <= k^2/4: at least k/2 - 1 sites lie off any template.
    assert beta_lo / 2 > Q(1, 100)
    # Alternative 1, v > k^2/4: containers at density 19/20 have excess b sqrt(v) <= b sqrt(2) m.
    a0 = Q(19, 20)
    b = a0 * (1 - a0**2) / (2 * a0**2 - 1)
    assert b == Q(741, 6440)
    assert (beta_lo - b * two_hi) / 2 > Q(1, 8) > Q(1, 100) > Q(1, 300)
    # Alternative 3, both capped rows, with the K = 96 interval cover (valid for tau <= 1/100):
    # mean hits / k <= 1/2 + (97 tau H0)/2, to be compared with 1 - (1/100)/beta.
    need = 1 - Q(1, 100) / beta_lo
    rows = []
    for tau, h0 in ((Q(1, 2000), Q(101, 100)), (Q(1, 135), Q(201, 200))):
        assert tau <= Q(1, 100)
        mean = Q(1, 2) + 97 * tau * h0 / 2
        assert mean + Q(1, 10) < need
        rows.append(mean)
    # Uncapped version at tau <= 1/300, L <= v <= 2M: mean hits / m <= beta/2 + 97 tau sqrt(2)/2.
    tau = Q(1, 300)
    mean_uncapped = beta_hi / 2 + 97 * tau * two_hi / 2
    assert mean_uncapped + Q(1, 50) < beta_lo - Q(1, 100)
    # Uncapped version, v <= k^2/4: |B0| <= sqrt(2v) + 1 <= k/sqrt(2) + 1.
    assert (1 - 1 / two_lo) * beta_lo > Q(1, 100)
    # Number of seeds: beta log 2 > 1/3 > 1/6, with log 2 = 2 atanh(1/3) > 2 (1/3 + 1/81).
    log2_lo = 2 * (Q(1, 3) + Q(1, 81))
    assert beta_lo * log2_lo > Q(1, 3) > Q(1, 6)
    # Prescribed lists: at most one label has both options in a cyclic Sidon set; k/2 - o(m) misses.
    assert beta_lo / 2 > Q(1, 225)

    # Theorem F: second moment of the hit probabilities 1 - d^2 of the fibres {x, x+1}.
    moment = sum((1 - d**2) ** 2 for d in DELETION)
    assert moment == Q(440913106, 10**8)
    core_lo, core_hi = sqrt_bounds(moment / 24)       # q = 3 is the worst base
    tau, rho = Q(1, 2000), Q(1, 20)
    total = core_hi + 97 * tau / three_lo + rho
    assert total < beta_lo
    # One site alone survives with probability at most 18/25 (used for the residual seeds).
    assert max(1 - d for d in DELETION) == Q(18, 25)
    assert beta_lo * Q(14, 43) > Q(1, 6)

    print(f"Theorem E: beta in [{float(beta_lo):.6f}, {float(beta_hi):.6f}], "
          f"mean misses per m off a cyclic container > {float((beta_lo - b * two_hi) / 2):.4f}, "
          f"mean hits per k in the two capped rows <= {float(rows[0]):.5f}, {float(rows[1]):.5f} "
          f"against {float(need):.5f}; uncapped mean hits per m <= {float(mean_uncapped):.5f}.")
    print(f"Theorem F: sum (1-d^2)^2 = {moment}, core bound {float(core_hi):.6f} m, "
          f"with container excess and edits {float(total):.6f} m < beta m.")


def check_small_family():
    """Every base-3 digit seed over the Ruzsa set for p = 11 is Sidon; unused digits have R = 0."""
    p, g = 11, 2
    ruzsa = []
    for i in range(p - 1):
        x = next(t for t in range(p * (p - 1)) if t % (p - 1) == i and t % p == pow(g, i, p))
        ruzsa.append(x)
    assert is_sidon(ruzsa)
    worst = 0
    for eps in product((0, 1), repeat=len(ruzsa)):
        seed = [3 * r + e for r, e in zip(ruzsa, eps)]
        assert is_sidon(seed)
        reps = Counter(x + y - z for x, y, z in product(seed, repeat=3))
        worst = max(worst, max(reps[3 * r + 1 - e] for r, e in zip(ruzsa, eps)))
    assert worst == 0
    print(f"p=11: all {2 ** len(ruzsa)} digit seeds are Sidon; no unused digit has a representation.")


def check_first_witness():
    """The paired-lift witness at M = 3272 satisfies the projected-progression alternative."""
    c, _density, _rho, M, sites = WITNESSES[0]
    k, v = len(sites), 2663
    assert M // 2 <= v <= 2 * M and 100**2 > M        # no edit is allowed: m/100 < 1
    residues = sorted({x % v for x in sites})
    assert len(residues) == k                         # injective projection
    gaps = [(residues[(i + 1) % k] - residues[i]) % v for i in range(k)]
    start = (max(range(k), key=gaps.__getitem__) + 1) % k
    index = [(residues[(start + t) % k] - residues[start]) % v for t in range(k)]
    L = index[-1] + 1
    assert is_sidon(index) and L == 1246
    for tau, h0 in ((Q(1, 2000), Q(101, 100)), (Q(1, 135), Q(201, 200))):
        assert L <= (h0 * k) ** 2                     # sqrt(L) <= H0 k
        assert k**2 >= (1 - tau) ** 2 * L             # |B0| >= (1 - tau) sqrt(L) with B0 = the indices
    print(f"c={c}: M={M}: v={v}, step 1, window of {L} residues, B0 = the {k} indices: "
          f"alternative 3 holds in both rows.")


def check_second_witness():
    """The witness at M = 15960 is a base-3 digit seed."""
    c, _density, _rho, M, sites = WITNESSES[1]
    k = len(sites)
    assert all(x % 3 in (0, 1) for x in sites)
    labels = [x // 3 for x in sites]
    assert is_sidon(labels) and 3 * max(labels) + 1 < M
    reps = Counter(x + y - z for x, y, z in product(sites, repeat=3))
    unused = [3 * (x // 3) + 1 - x % 3 for x in sites]
    assert not set(unused) & set(sites)
    assert max(reps[x] for x in unused) == 0
    inside = sum(sites[0] < x < sites[-1] for x in unused)
    assert inside >= k - 2 and 25 * inside**2 > M     # more than m/5 poorly represented sites
    edits = isqrt(M) // 100
    assert (100 * edits) ** 2 <= M < (100 * (edits + 1)) ** 2 and edits == 1
    print(f"c={c}: M={M}: digit seed over {k} Sidon labels in [0, {max(labels)}]; "
          f"{inside} unused digits inside the span, none with a representation; "
          f"one edit allowed in alternative 3 (search_alt3.py finds no admissible window).")


def check_search_log():
    path = os.path.join(HERE, "search_alt3.log")
    lines = [line.strip() for line in open(path) if line.strip()]
    assert len(lines) == 3, lines
    assert lines[0].startswith("c=89/100: M=3272, k=36, edits allowed 0, window cap 1322;")
    assert "1 of them with an integer Sidon index set; classes modulo g>=2 holding k-edits sites: [];" in lines[0]
    assert lines[1] == "v=2663, e=1, gcd=1, window length 1246, 36 sites"
    assert lines[2].startswith("c=3/4: M=15960, k=67, edits allowed 1, window cap 4579;")
    assert "0 of them with an integer Sidon index set; classes modulo g>=2 holding k-edits sites: [];" in lines[2]
    print("search_alt3.log: one admissible window for M=3272 (v=2663), none for M=15960.")


if __name__ == "__main__":
    check_constants()
    check_small_family()
    check_first_witness()
    check_second_witness()
    check_search_log()
