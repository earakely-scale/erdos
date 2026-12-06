"""Exact checks for the constants, projections and row examples in NOTES.md."""

import json
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path

HUNT = Path(__file__).resolve().parents[1] / "lower-hunt"
sys.path.insert(0, str(HUNT))
from diagnostics import symbol_count
from hosts import ruzsa, search_primes, small_hosts


def sqrt_bounds(x):
    """Outward rational bounds for the square root of a nonnegative rational."""
    scale = 10**15
    n = isqrt(x.numerator * scale**2 // x.denominator)
    return F(n, scale), F(n + 1, scale)


def exp_minus_bounds(x):
    """Odd and even Taylor truncations bracket exp(-x) on [0, 2]."""
    assert 0 <= x <= 2
    term = total = F(1)
    for j in range(1, 36):
        term *= -x / j
        total += term
    return total, total - term * x / 36


def check_energy_and_rows():
    c0_sq = F(4, 27)
    assert F(16, 108) == c0_sq
    for progression_density in [F(0), F(1, 12), F(1, 4)]:
        a = 3 * (1 - progression_density) / 4
        bracket = 1 / (2 * a) - (1 - progression_density) / (8 * a**2)
        assert a * bracket**2 == c0_sq / (1 - progression_density)

    # At m/N = 3/4 these are the progression and extra-bin multipliers.
    a = F(3, 4)
    assert a / (8 * a**2) ** 2 == c0_sq / 4
    assert 1 / a == 9 * c0_sq
    triple_term = 1 / (16 * 6 * a**2)
    fourth_term = 1 / (16 * 24 * a**3)
    assert triple_term - fourth_term == F(1, 81)
    assert 2 * triple_term - fourth_term == F(5, 162)

    # Set C = c*sqrt(3). Divide the pair gains by c0 to work over Q.
    for c in [F(1, 2), F(1), F(5)]:
        for rho in [F(1, 10), F(3, 4), F(1)]:
            selected = rho / (2 * (3 + 2 * c))
            assert selected == 3 * rho / (2 * (9 + 6 * c))
            light = rho / 2 * min(F(1, 3), 1 / (1 + 2 * c))
            assert light >= selected
        # At the optimum t=(2/C)^(1/3) for independent alteration.
        energy_constant = 2 / c**3
        assert c - energy_constant * c**4 / 8 == 3 * c / 4
    eta = F(1, 2)
    m = 1 + 8 / eta
    assert m == 17 and (eta / 4) ** 2 / m**2 == F(1, 18496)

    def phi_sq(sigma):
        return (12 * sigma - 1) ** 3 / (7776 * sigma)

    assert phi_sq(F(1)) == F(1331, 7776)
    assert c0_sq / phi_sq(F(1)) == F(1152, 1331)
    assert phi_sq(F(93867981, 10**8)) < c0_sq < phi_sq(F(93867982, 10**8))
    c_lo, c_hi = sqrt_bounds(c0_sq)
    row_lo, row_hi = sqrt_bounds(phi_sq(F(1)))
    assert F(288239, 10**7) < row_lo - c_hi < row_hi - c_lo < F(28824, 10**6)
    assert phi_sq(F(19, 20)) == F(17576, 115425)
    assert phi_sq(F(19, 20)) > (c_hi + F(1, 200)) ** 2
    assert c0_sq / (F(6, 49) ** 2 * 14) == F(343, 486)
    assert F(25, 108) ** 2 * 3 > F(2, 5) ** 2
    assert (1 - 3 * F(1, 30)) / 2 == F(9, 20)
    assert F(13, 30) ** 2 * 3 - F(3, 4) ** 2 == F(1, 1200)
    print("Full-row gain in (0.0288239, 0.0288240), density root in (0.93867981, 0.93867982).")


def check_modular_constants():
    c0_sq = F(4, 27)
    t_sq = F(3, 4)
    assert t_sq * c0_sq == F(1, 9)
    # Check the smaller quadratic root in (4) at both scales in the text.
    for j, t_over_c0, radical, cap in [
        (1, F(9, 4), F(1, 3), F(1, 2)),
        (2, F(2), F(1, 2), F(16, 27)),
    ]:
        assert radical**2 == 1 - F(j + 1, j) / t_over_c0
        assert j * c0_sq * t_over_c0**2 * (1 - radical) == cap
    # g_t(z)/c0 at t=sqrt(3)/2. Three inputs determine the quadratic in e.
    for e in [F(0), F(1, 8), F(1, 4)]:
        z = F(1, 2) + e
        assert 3 * z * (1 - z / (2 * t_sq)) == 1 + e - 2 * e**2
    # At optimal t^2=3 theta/2, g_t(theta)^2/theta is independent of theta.
    assert F(2, 3) * (1 - F(1, 3)) ** 2 == 2 * c0_sq

    def span_coefficient(m, x):
        return 1 / x - m / (2 * x * (m * x**2 + 1))

    spans = [(64, F(25655, 47097), F(49, 90)), (16, F(6671, 12105), F(11, 20))]
    for m, expected, lower in spans:
        assert min(span_coefficient(m, x) for x in [F(7, 6), F(9, 7)]) == expected
        assert expected > lower and lower**2 > 2 * c0_sq

    for x in [F(17, 20), F(15, 16)]:
        value = sum((-1) ** (j + 1) * x ** (1 - 2 * j) / factorial(j)
                    for j in range(1, 7))
        assert value > F(127, 200)
    assert F(127, 200) - F(1, 400) == F(253, 400)
    assert F(253, 400) ** 2 - F(63, 100) ** 2 * F(257, 256) == F(4111, 2560000)
    print("Modular caps 1/3, 1/2 and 16/27, sparse-box, level and dense-box constants verified.")


def check_singer_contents():
    # On [0,n), the symbol of i is v_0 + i*(v_1-v_0), so c_ij = j-i.
    n = 8
    for m in [7, 13, 21]:
        gcd_sum = sum(gcd(j - i, m) for j in range(n) for i in range(j))
        collisions = 0
        max_occupied = 0
        for slope in range(m):
            counts = Counter(i * slope % m for i in range(n))
            collisions += sum(comb(k, 2) for k in counts.values())
            max_occupied = max(max_occupied, len(counts))
        assert collisions == gcd_sum
        assert max_occupied >= n - F(gcd_sum, m)

    for epsilon in [F(0), F(1, 4), F(1, 2), F(1)]:
        beta = 3 * (1 + 2 * epsilon) / 2
        retained = 1 - (F(1, 2) + epsilon) / beta
        coefficient_sq = retained**2 / beta
        assert retained == F(2, 3)
        assert coefficient_sq == F(4, 27) * 2 / (1 + 2 * epsilon)
        assert (coefficient_sq > F(4, 27)) == (epsilon < F(1, 2))
    print("Singer gcd collision sums at 7, 13 and 21 and the density threshold verified.")


def check_interval_models():
    p = F(1, 2)
    # L > 1/p² scores below L=1, even with every fibre occupied.
    scores_sq = [(1 - (1 - p)**length)**2 / (length * p) for length in range(1, 5)]
    assert max(scores_sq) == scores_sq[1] == F(3, 4)**2
    # At p = 2-sqrt(2), L=2 ties L=1. For L>=3 we have L*p²>1.
    root_lo, root_hi = sqrt_bounds(F(2))
    density_lo, density_hi = 2 - root_hi, 2 - root_lo
    assert (2 - density_hi)**2 <= 2 <= (2 - density_lo)**2
    assert 3 * density_lo**2 > 1
    _, exp_upper = exp_minus_bounds(F(1))
    assert (1 - exp_upper)**2 / 2 > F(4, 27)

    # At half retention and two lifts the normalization sqrt(2p) is one.
    sieves = [
        ([F(1), F(1, 3), F(1, 3), F(1, 3)], 1, F(7, 9)),
        ([F(x, 200) for x in (200, 97, 102, 101, 91, 58, 100,
                              102, 100, 58, 91, 101, 102, 97)], 7, F(14999, 20000)),
    ]
    for deletion, step, expected in sieves:
        d = len(deletion)
        assert sum(deletion) / d == 1 - p
        missed = sum(prob * deletion[(i + step) % d] for i, prob in enumerate(deletion)) / d
        assert 1 - missed == expected

    # v/M -> 3/8 in the eight-block example. Group the lifts by starting block.
    deletion = [F(x, 100) for x in (55, 62, 30, 53, 62, 64, 28, 46)]
    assert sum(deletion) / 8 == 1 - p
    occupied = sum(1 - prod(deletion[start::3]) for start in range(3)) / 3
    assert F(3, 8) / p * occupied**2 == F(135421579107, 250000000000)
    print("Half-density coefficients for uniform sampling, two periodic sieves and eight blocks verified.")


def check_fixed_characteristics():
    def score_sq(z_sq, j):
        numerator = 2 * j * z_sq - 1
        assert numerator > 0
        return numerator**2 / ((j * (j + 1))**2 * z_sq**3)

    for j in range(1, 6):
        for k in range(20):
            slack = j * (j + 1) * (k > 0) - 2 * j * k + k * (k - 1)
            assert slack >= 0
            assert slack == ((k - j) * (k - j - 1) if k else 0)

    for p, cap in [(3, F(343, 486)), (5, F(1331, 1350))]:
        a = p + F(1, 2)
        c_sq = p**2 / a**3
        assert F(4, 27) / c_sq == cap
        assert p - 1 < p**2 / a < p
        assert score_sq(a / p**2, p) == score_sq(a, 1) == c_sq
        for r in range(1, p):
            z_sq = F(1, r)
            assert score_sq(z_sq, r) == score_sq(z_sq, r + 1) == F(r, (r + 1)**2)
            assert score_sq(z_sq, r) > c_sq
        assert c_sq * (p - 1) < 1

        for d in range(p, 4097):
            q = p
            while p**2 * q**2 < a * d:
                q *= p
            assert a / p**2 <= F(q**2, d) <= a
            j = (d + q**2 - 1) // q**2
            bound = F(2 * j * d * q**2 - d * (d - 1), j * (j + 1) * q**3)
            assert bound > 0 and bound**2 >= c_sq * d
        print(f"p={p} gives coefficient squared {c_sq} and density cap {cap}. "
              "All joins and class counts through 4096 verified.")

    _, c0_upper = sqrt_bounds(F(4, 27))
    assert F(3, 4) * F(72, 343) > (c0_upper + F(1, 100))**2


def check_plane_collision_mean():
    # The input has 27 distinct symbols and the target only nine cells.
    p = 3
    points = list(product(range(p), repeat=3))
    forms = [[sum(a * x for a, x in zip(coeffs, point)) % p for point in points]
             for coeffs in points]
    occupied = collisions = 0
    for first, second in product(forms, repeat=2):
        fibres = Counter(zip(first, second))
        occupied += len(fibres)
        collisions += sum(k * (k - 1) for k in fibres.values())
    maps = len(forms)**2
    h = len(points)
    assert p**2 * collisions == maps * h * (h - 1)
    for j in range(1, 6):
        assert j * (j + 1) * occupied >= 2 * j * h * maps - collisions
    print(f"Ordered pair mean and integer fibre bounds checked on all {maps} ternary plane projections.")


def check_fibre_matching():
    # Base 16 separates the two coordinates in every source pair sum.
    fibres = {}
    for x, y in product(range(6), range(5)):
        fibres.setdefault((x % 3, y % 3), []).append(x + 16 * y)
    for index in range(6):
        assigned = {}
        for i, (label, points) in enumerate(fibres.items()):
            if (i + index) % 4:
                left = points[index % len(points)]
                right = points[(index + 1) % len(points)]
                assigned[label] = (left, right)
        counts = Counter(abs(left - right) for left, right in assigned.values())
        bound = F(3 * len(fibres), 9)
        bound += sum(F(3**2 * n, 9 * (3 + n - 1)) for n in counts.values())
        lifted_size = 0
        for z, w in product(range(3), repeat=2):
            labels = [((x + z) % 3, (x**2 + w) % 3) for x in range(3)]
            used_gaps, lift = set(), []
            for label in labels:
                if label in assigned:
                    pair = assigned[label]
                    gap = abs(pair[0] - pair[1])
                    if gap not in used_gaps:
                        used_gaps.add(gap)
                        lift.extend(pair)
                        continue
                lift.append(fibres[label][0])
            sums = {x + y for x, y in combinations_with_replacement(lift, 2)}
            assert len(sums) == comb(len(lift) + 1, 2)
            lifted_size += len(lift)
        assert F(lifted_size, 9) >= bound
    print("54 plane translates checked with assigned pairs, including every doubled sum.")


def check_poisson_optimum():
    lo = F(1256431208, 10**9)
    hi = F(1256431209, 10**9)
    exp_lo, _ = exp_minus_bounds(lo)
    _, exp_hi = exp_minus_bounds(hi)
    assert (1 + 2 * lo) * exp_lo > 1
    assert (1 + 2 * hi) * exp_hi < 1
    v_lo = (1 - exp_minus_bounds(lo)[1]) / sqrt_bounds(hi)[1]
    v_hi = (1 - exp_minus_bounds(hi)[0]) / sqrt_bounds(lo)[0]
    assert F(63817268, 10**8) < v_lo < v_hi < F(63817270, 10**8)
    exp_lower, exp_upper = exp_minus_bounds(F(1))
    assert F(63, 100) < 1 - exp_upper < 1 - exp_lower < v_lo
    exp_lower, exp_upper = exp_minus_bounds(F(5, 4))
    assert F(2, 5) * (1 - exp_upper) ** 2 > F(9, 20) ** 2
    assert F(4, 5) * (1 - exp_lower) ** 2 < v_lo**2
    print("Poisson optimum in (0.63817268, 0.63817270).")


def ordered_differences(points):
    # The coordinates encode x+y*sqrt(2) exactly.
    return Counter((x - z, y - w) for x, y in points for z, w in points)


def check_binary_rows():
    for k in range(2, 7):
        length = k**2
        model = {2 * length * 2**i + j: i * length + j
                 for i in range(k) for j in range(length)}
        assert set(model.values()) == set(range(k**3))
        counts = Counter(x - y for x in model for y in model)
        energy = sum(count**2 for count in counts.values())
        assert 3 * energy == (2 * k**2 - k) * (2 * length**3 + length)
        assert sum(d > 0 for d in counts) == length - 1 + comb(k, 2) * (2 * length - 1)
        sums = {}
        for x, y in combinations_with_replacement(model, 2):
            image_sum = model[x] + model[y]
            assert sums.setdefault(x + y, image_sum) == image_sum
    print("Binary-row energies, positive gaps and interval maps verified for k=2 through 6.")


def check_certified_hosts():
    with (HUNT / "results.jsonl").open() as source:
        rows = {row["name"]: row for row in map(json.loads, source) if "restriction_indices" in row}
    scores = []
    for host in small_hosts():
        row = rows.pop(host.name)
        n, p = len(host.points), row["p"]
        assert p == search_primes(n)[0]
        restriction = [host.points[i] for i in row["restriction_indices"]]
        d, _ = symbol_count(restriction, p)
        assert d == row["restriction"] == len(restriction)
        score = F(d, p) - F(comb(d, 2), p**3)
        if host.name.startswith("dilates-"):
            q = row["parameters"]["q"]
            template, modulus = ruzsa(q)
            copies = row["parameters"]["maps"]
            unit, shift = copies[0]
            planted = {(unit * x + shift) % modulus for x in template}
            assert gcd(unit, modulus) == 1 and len(planted) == q - 1
            assert planted.issubset(host.points)
            assert len(copies)**5 <= q**3 < (len(copies) + 1)**5
            assert n**5 <= q**8
            score = max(score, F(q - 1))
        assert score > 0
        scores.append((score**2 / n, host.name))
    assert not rows and len(scores) == 27
    assert min(scores) == (F(83521, 500000), "rigid-32-530")
    assert F(83521, 500000) > F(2, 5)**2
    assert (F(2, 5) - F(1, 200))**2 > F(4, 27)
    print("All 27 certified hosts exceed the 1/200 test margin. "
          "The minimum squared normalized bound is 83521/500000.")


def check_ternary_rows(r):
    labels = [0]
    for _ in range(r):
        labels = [3 * x + digit for x in labels for digit in (0, 1)]
    k = len(labels)
    rows = [(2 * k * x + j, 0) for x in labels for j in range(k)]
    n = len(rows)
    b = 0
    while (b + 1) ** 3 <= n**2:
        b += 1
    added = [(0, j) for j in range(1, b + 1)]
    total = n + b
    old = ordered_differences(rows)
    all_gaps = ordered_differences(rows + added)
    assert len(old) == 3**r * (2 * k - 1)
    old_energy = sum(v**2 for v in old.values())
    energy = sum(v**2 for v in all_gaps.values())
    assert 3 * old_energy == 6**r * (2 * k**3 + k)
    assert old_energy <= energy <= old_energy + 4 * b * total**2
    cross = {(-x, j) for x, _ in rows for _, j in added}
    assert len(cross) == b * n and cross <= all_gaps.keys()
    # Choose one sign for each gap. Opposite differences have equal counts.
    positive_counts = [v for gap, v in all_gaps.items() if gap > (0, 0)]
    assert sum(positive_counts) == comb(total, 2)
    new_pairs = n * b + comb(b, 2)
    for cutoff in [F(1, 2), F(1), F(2)]:
        light = sum(v for v in positive_counts if v**2 <= cutoff**2 * total)
        assert max(0, light - new_pairs) ** 2 <= cutoff**2 * total * len(old) ** 2
    print(f"r={r}: n={n}, added={b}, cross gaps={len(cross)}, |A-A|={len(all_gaps)}")


if __name__ == "__main__":
    check_energy_and_rows()
    check_modular_constants()
    check_singer_contents()
    check_interval_models()
    check_fixed_characteristics()
    check_plane_collision_mean()
    check_fibre_matching()
    check_poisson_optimum()
    check_binary_rows()
    check_certified_hosts()
    for rank in range(1, 5):
        check_ternary_rows(rank)
