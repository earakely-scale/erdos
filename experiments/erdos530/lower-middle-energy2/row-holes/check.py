"""Exact finite checks for the perforated-row Sidon bound in NOTES.md.

Standard library, exact rationals.  The full-row checker is imported, not copied:
its `relation`, `all_hits_probability` and `three_hit_floor` are used as they
stand.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, comb, floor, isqrt, prod
from pathlib import Path
from runpy import run_path


FULL = run_path(str(Path(__file__).resolve().parents[1] / "full-rows" / "check.py"))
PRIOR = FULL["PRIOR"]
HALF = Q(1, 2)
BASE_SQ = Q(4, 27)              # c0^2, c0 = 2/(3 sqrt 3)


# --------------------------------------------------------------------------
# 1. Three rows hitting one window, at prescribed offset sets.
# --------------------------------------------------------------------------

def triple_hits(labels, rows, m, eta):
    """Exact probability that the three rows all hit [0,1/2) at offsets of `rows`.

    Same formula as full-rows `all_hits_probability` (the hit probability at
    offsets (j1,j2,j3) depends only on J = c.j), with the count of J taken over
    rows[0] x rows[1] x rows[2] instead of the full cube.
    """
    coeff = FULL["relation"](labels)
    low = sum(min(0, c) * HALF for c in coeff)
    widths = [abs(c) * HALF for c in coeff]
    high = low + sum(widths)
    volume = prod(widths)
    knots = [(low + sum(included), (-1) ** size)
             for size in range(4) for included in combinations(widths, size)]

    def density(z):
        return sum(sign * max(0, z - knot) ** 2 for knot, sign in knots) / (2 * volume)

    def distribution(z):
        return sum(sign * max(0, z - knot) ** 3 for knot, sign in knots) / (6 * volume)

    offset_sums = Counter(sum(c * j for c, j in zip(coeff, offsets))
                          for offsets in product(*rows))
    shortest = 1 / (1 + eta)
    total = Q(0)
    for offset_sum, count in offset_sums.items():
        a, b = sorted((Q(offset_sum), offset_sum * shortest))
        for period in range(ceil((low - b) / m), floor((high - a) / m) + 1):
            shift = period * m
            if a == b:
                mean_density = density(a + shift)
            else:
                mean_density = (distribution(b + shift) - distribution(a + shift)) / (b - a)
            total += count * mean_density
    return total / (8 * m ** 2)


def ap_closed_form(rows, m, eta):
    """Section 4 of NOTES.md: rows with labels in arithmetic progression, m >= 2L.

    Offsets with J = j1 - 2 j2 + j3 = 0 hit together with probability 1/(8 m^2),
    those with |J| = 1 with probability E(1-h)^2 / (4 m^2) = delta^2 / (12 m^2),
    delta = eta/(1+eta), and no others hit together.
    """
    delta = eta / (1 + eta)
    counts = Counter(j1 - 2 * j2 + j3 for j1, j2, j3 in product(*rows))
    return (Q(counts[0], 8) + (counts[1] + counts[-1]) * delta ** 2 / 12) / m ** 2


# --------------------------------------------------------------------------
# 2. Exact occupancy of three-row boxes.
# --------------------------------------------------------------------------

def occupancy(rows, m, triple):
    """P(V > 0) = E V - E C(V,2) + P(V = 3) for three rows (G(3) = 1).

    The first two moments are exact by pairwise independence of the starts and
    because a row hits a window at most once.
    """
    sizes = [len(r) for r in rows]
    pairs = sum(a * b for a, b in combinations(sizes, 2))
    return Q(sum(sizes), 2 * m) - Q(pairs, 4 * m ** 2) + triple


LENGTH, M, ETA = 16, 30, HALF
EVERY = tuple(range(LENGTH))
EVEN = tuple(range(0, LENGTH, 2))
ODD = tuple(range(1, LENGTH, 2))
PATTERNS = {
    "one hole":       (EVERY, tuple(j for j in EVERY if j != 8), EVERY),
    "middle block":   (EVERY, tuple(j for j in EVERY if not 6 <= j <= 9), EVERY),
    "short rows":     (EVERY[:12], EVERY[:12], EVERY[:12]),
    "residues mod 7": tuple(tuple(j for j in EVERY if (5 * j + 3 * x) % 7) for x in range(3)),
    "same parity":    (EVEN, EVERY, EVEN),
    "parity":         (EVEN, EVERY, ODD),
}
LABELS = {
    "AP (0,1,2)": (0, 1, 2),
    "(1,2,4)": (1, 2, 4),
    "(1,16,49)": (1, 16, 49),
    "free": None,
}


def box_triple(labels, rows):
    if labels is None:      # three independent uniform starts
        return Q(prod(len(r) for r in rows), 8 * M ** 3)
    return triple_hits(labels, rows, M, ETA)


def check_boxes():
    full = (EVERY, EVERY, EVERY)
    # The bracket of (2) for these boxes (k = 3, D = 3); it vanishes for so few rows.
    H, distance = (LENGTH - 1) / (1 + ETA), 3
    one, two = 3 * H / M, 3 * (H / M) ** 2
    close = 3 * (H ** 2 - max(0, H - distance) ** 2) / M ** 2
    bracket = FULL["three_hit_floor"](ETA, distance) * max(0, Q(2, 3) * (two - one / 2) - 3 * close)
    box_pairs = Q(3 * LENGTH ** 2, 4 * M ** 2)
    print("labels      holes           density  10^4 T3(A)/T3(B)  10^4 product  "
          "10^4 rho/E[Delta]")
    worst = Q(0)
    for name, labels in LABELS.items():
        t_full = box_triple(labels, full)
        if labels is not None:
            assert t_full == FULL["all_hits_probability"](labels, LENGTH, M, ETA)
        p_full = occupancy(full, M, t_full)
        for holes, rows in PATTERNS.items():
            t = box_triple(labels, rows)
            p = occupancy(rows, M, t)
            n = sum(len(r) for r in rows)
            deleted = Q(3 * LENGTH - n, 2 * M)          # E[Delta]
            rho = p_full - p                            # P(V_A = 0 < V_B)
            assert 0 <= t <= t_full and 0 < p <= p_full <= 1
            # Deletion inequality (5) and its exact form (7).
            assert 0 <= rho <= deleted
            pair_loss = Q(sum(a * b for a, b in combinations([LENGTH] * 3, 2))
                          - sum(len(a) * len(b) for a, b in combinations(rows, 2)), 4 * M ** 2)
            assert t_full - t == pair_loss - deleted + rho
            # The surplus of A is the triple term; the surplus kept by (5) is
            # t_full - pair_loss, which can be negative.
            assert t >= t_full - pair_loss
            # Theorem 2 and its refinement (2') on this box.
            assert p >= Q(n, 2 * M) - box_pairs + bracket
            assert p >= Q(n, 2 * M) - (box_pairs - pair_loss) + max(0, bracket - pair_loss)
            density_product = Q(prod(len(r) for r in rows), LENGTH ** 3)
            worst = max(worst, rho / deleted)
            print(f"{name:<11} {holes:<15} {str(Q(n, 3 * LENGTH)):>7}  "
                  f"{floor(10**4 * t / t_full):>16}  {floor(10**4 * density_product):>12}  "
                  f"{floor(10**4 * rho / deleted):>17}")
    print(f"Deletion inequality verified on {len(LABELS) * len(PATTERNS)} perforated boxes; "
          f"largest rho/E[Delta] = {worst} = {float(worst):.4f}.")


def check_parity_obstruction():
    """Section 4: the three-hit probability of a perforated AP triple."""
    for length, m, eta in [(16, 32, HALF), (16, 40, Q(1, 4)), (24, 48, Q(1, 10)),
                           (24, 60, Q(1, 100))]:
        every = tuple(range(length))
        even, odd = every[0::2], every[1::2]
        delta = eta / (1 + eta)
        for rows in [(every, every, every), (even, every, odd), (even, every, even),
                     (even, even, even), (every[:7], every[3:], odd)]:
            assert triple_hits((0, 1, 2), rows, m, eta) == ap_closed_form(rows, m, eta)
            assert triple_hits((3, 10, 17), rows, m, eta) == ap_closed_form(rows, m, eta)
        full = ap_closed_form((every, every, every), m, eta)
        kill = ap_closed_form((even, every, odd), m, eta)
        keep = ap_closed_form((even, every, even), m, eta)
        # Opposite parities: only |J| = 1 survives, at most |J_x||J_z| pairs for each sign.
        assert kill <= Q(length ** 2, 2) * delta ** 2 / (12 * m ** 2)
        assert full >= Q(length ** 2, 16 * m ** 2)
        assert kill / full <= Q(2, 3) * delta ** 2 < Q(2, 3) * eta ** 2
        # Equal parities: a quarter of the offset triples, almost half of the solutions.
        assert keep / full >= 1 / (2 + 8 * delta ** 2 / 3) > Q(2, 5)
    print("Parity obstruction: closed form matches the general formula on 40 perforated "
          "AP triples; opposite parities keep at most (2/3) eta^2 of the three-hit term.")


# --------------------------------------------------------------------------
# 3. The surplus bookkeeping identity.
# --------------------------------------------------------------------------

def surplus(v):
    return comb(v - 1, 2) if v >= 1 else 0


def check_identity():
    for kept in range(65):
        for deleted in range(65):
            total = kept + deleted
            lonely = 1 if kept == 0 < deleted else 0
            assert (surplus(total) - surplus(kept)
                    == deleted * kept + comb(deleted, 2) - deleted + lonely)
            assert comb(total, 2) == comb(kept, 2) + deleted * kept + comb(deleted, 2)
            assert (total > 0) == (total - comb(total, 2) + surplus(total) > 0)
            assert (1 if total > 0 else 0) == total - comb(total, 2) + surplus(total)
    print("Surplus identity (6) verified for 0 <= V_A, Delta <= 64.")


# --------------------------------------------------------------------------
# 4. Constants.
# --------------------------------------------------------------------------

def coefficient_sq(sigma, load):
    """Square of ((12 sigma - 1) load - 2 load^2) / (24 sqrt(sigma load))."""
    return ((12 * sigma - 1) * load - 2 * load ** 2) ** 2 / (576 * sigma * load)


def best_sq(sigma):
    return (12 * sigma - 1) ** 3 / (7776 * sigma)


def threshold_poly(sigma):
    return (12 * sigma - 1) ** 3 - 1152 * sigma


def check_constants():
    for sigma in [Q(7, 12), Q(3, 4), Q(19, 20), Q(1)]:
        load = (12 * sigma - 1) / 6
        assert coefficient_sq(sigma, load) == best_sq(sigma)
        for other in [load - Q(1, 50), load + Q(1, 50), Q(4, 3)]:
            assert coefficient_sq(sigma, other) <= best_sq(sigma)
    assert best_sq(Q(1)) == Q(1331, 7776)                 # full rows, Theorem 1 there
    # sigma_* is the root of (12 s - 1)^3 = 1152 s in (7/12, 1).
    assert threshold_poly(Q(7, 12)) < 0 < threshold_poly(Q(1))
    lo, hi = Q(9386, 10000), Q(9387, 10000)
    assert threshold_poly(lo) < 0 < threshold_poly(hi)
    assert all(best_sq(s) > BASE_SQ for s in [hi, Q(94, 100), Q(19, 20)])
    assert all(best_sq(s) < BASE_SQ for s in [lo, Q(15, 16), Q(9, 10)])
    # Certified density 19/20: coefficient > 39/100 > 385/1000 > c0.
    sigma = Q(19, 20)
    assert best_sq(sigma) == Q(17576, 115425)
    assert best_sq(sigma) > Q(39, 100) ** 2 and Q(385, 1000) ** 2 > BASE_SQ
    # Plain deletion from the full-row theorem at its own load 11/6 is weaker.
    assert coefficient_sq(sigma, Q(11, 6)) < best_sq(sigma)
    # Parent scale: the rows carry a fraction alpha of the input.
    alpha = {s: BASE_SQ / best_sq(s) for s in [Q(1), Q(49, 50), Q(19, 20)]}
    assert alpha[Q(1)] == Q(1152, 1331) and alpha[Q(19, 20)] == Q(4275, 4394)
    for s, a in alpha.items():                      # alpha (12 s - 1)^3 = 1152 s
        assert a * (12 * s - 1) ** 3 == 1152 * s
    print(f"sigma_* in ({float(lo)}, {float(hi)}); coefficient^2 at 19/20 = {best_sq(sigma)} "
          f"> (39/100)^2 > 4/27")
    print("alpha needed: " + ", ".join(f"sigma={s}: {a} = {float(a):.4f}"
                                       for s, a in alpha.items()))

    # A finite instance of (2): k = 10^4 rows of length 10^8, one point in twenty missing.
    k, length = 10 ** 4, 10 ** 8
    n = k * length * 19 // 20
    load = Q(26, 15)
    q = isqrt(int(k * length / load))
    while not PRIOR["is_prime"](q):
        q += 1
    m, b = q * (q - 1), q - 1
    assert m >= length
    eta, distance = Q(1, 100), 10 ** 4
    H = (length - 1) / (1 + eta)
    one, two = k * H / m, comb(k, 2) * (H / m) ** 2
    close = comb(k, 2) * (H ** 2 - max(0, H - distance) ** 2) / m ** 2
    extra = FULL["three_hit_floor"](eta, distance) * max(0, Q(2, 3) * (two - one / 2) - 3 * close)
    bound = b * (Q(n, 2 * m) - comb(k, 2) * Q(length, 2 * m) ** 2 + extra)
    # (2') with all rows of the same size: the same value while the bracket exceeds
    # the pair loss, and never below the pair bound of A itself.
    own_pairs = comb(k, 2) * Q(19 * length // 20, 2 * m) ** 2
    pair_loss = comb(k, 2) * Q(length, 2 * m) ** 2 - own_pairs
    refined = b * (Q(n, 2 * m) - own_pairs + max(0, extra - pair_loss))
    assert extra > pair_loss > 0 and refined == bound
    assert extra > 0 and bound ** 2 > Q(388, 1000) ** 2 * n and Q(388, 1000) ** 2 > BASE_SQ
    base = isqrt(4 * n // 27)                              # floor(c0 sqrt N)
    print(f"N = {n}, q = {q}, guaranteed size = {ceil(bound)}, "
          f"floor(c0 sqrt N) = {base}")


if __name__ == "__main__":
    check_boxes()
    check_parity_obstruction()
    check_identity()
    check_constants()
