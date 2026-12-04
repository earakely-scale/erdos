"""Exact checks for the two-representative Sidon lift in differences.md."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import ceil, comb, isqrt
from pathlib import Path
from runpy import run_path


EXPERIMENTS = Path(__file__).resolve().parents[1]
is_sidon = run_path(str(EXPERIMENTS / "lower-structured" / "check.py"))["is_sidon"]
ruzsa = run_path(str(EXPERIMENTS / "upper-stability" / "verify_independent.py"))["ruzsa"]


def gap_counts(points):
    return Counter(y - x for x, y in combinations(sorted(points), 2))


def additive_energy(points):
    ordered_sums = Counter(x + y for x in points for y in points)
    return sum(count**2 for count in ordered_sums.values())


def gap_weight(b, r):
    return min(Q(1, 3), Q(b, b + r - 1))


def energy_bound(n, energy, b, h):
    pairs = comb(n, 2)
    mean = Q(energy - 2 * n**2 + n, 2 * b * pairs)
    return b * (n * h - pairs * h**2 + pairs * h**2 / (3 + mean))


def check_translates():
    cases = 0
    for m in range(1, 8):
        subsets = [s for size in range(1, m + 1) for s in combinations(range(m), size)]
        for template in subsets:
            if not is_sidon(template, m):
                continue
            b = len(template)
            translates = [{(j + t) % m for j in template} for t in range(m)]
            for labels in subsets:
                n = len(labels)
                hits = [len(selected.intersection(labels)) for selected in translates]
                assert sum(hits) == b * n
                assert sum(x * (x - 1) for x in hits) <= n * (n - 1)
                assert sum(x > 0 for x in hits) * (b + n - 1) >= b**2 * n
                cases += 1
    print(f"Translate inequality on {cases:,} template and label-set pairs, m = 1,...,7")


def lift(fibres):
    """Take both endpoints in the first size-two fibre of each positive gap."""
    kept = []
    doubles = Counter()
    for fibre in fibres:
        if fibre:
            kept.append(fibre[0])
        if len(fibre) == 2:
            gap = fibre[1] - fibre[0]
            if gap not in doubles:
                kept.append(fibre[1])
            doubles[gap] += 1
    return kept, doubles


def field_outcomes(points, m, template, prime):
    assert prime > max(points) - min(points)
    assert prime > 1 and all(prime % i for i in range(2, isqrt(prime) + 1))
    stop = m * (prime // (2 * m))
    translates = [[(j + t) % m for j in template] for t in range(m)]
    for u in range(prime):
        for v in range(prime):
            fibres = [[] for _ in range(m)]
            for x in points:
                y = (u * x + v) % prime
                if y < stop:
                    fibres[y % m].append(x)
            for labels in translates:
                yield 1, [fibres[j] for j in labels]


def torus_outcomes(points, m, template):
    """Exact area of each phase cell. A uniform phi absorbs the template translate."""
    # Edges in phi cross or wrap when 2m*(x-y)*theta is integral.
    # Include the stationary cut at phi=0 by including the coordinate zero.
    cuts = {Q(0), Q(1)}
    for d in gap_counts(set(points) | {0}):
        period = 2 * m * d
        cuts.update(Q(i, period) for i in range(1, period))
    cuts = sorted(cuts)
    edges = [Q(j, 2 * m) for j in range(2 * m)]
    for left, right in zip(cuts, cuts[1:]):
        theta = (left + right) / 2
        images = [x * theta % 1 for x in points]
        breaks = sorted({Q(0), Q(1)} | {(edge - z) % 1 for edge in edges for z in images})
        # Each width is affine between theta cuts, so its midpoint value integrates exactly.
        for low, high in zip(breaks, breaks[1:]):
            phi = (low + high) / 2
            fibres = [[] for _ in range(m)]
            for x, z in zip(points, images):
                slot = int(2 * m * ((z + phi) % 1))
                if slot % 2 == 0:
                    fibres[slot // 2].append(x)
            yield (right - left) * (high - low), [fibres[j] for j in template]


def check_law(name, points, m, template, h, outcomes, expected_mass):
    assert tuple(sorted(set(points))) == points and is_sidon(template, m)
    b, n = len(template), len(points)
    gaps = gap_counts(points)
    mass = occupied = surplus = extras = 0
    trials = peak = repeated_gap_trials = 0
    point_mass, pair_mass, bonus_mass = Counter(), Counter(), Counter()
    for weight, fibres in outcomes:
        kept, doubles = lift(fibres)
        assert is_sidon(kept)  # Includes all diagonal pair sums.
        sizes = [len(fibre) for fibre in fibres if fibre]
        used = len(sizes)
        gamma = sum(comb(k - 1, 2) for k in sizes)
        assert used == sum(sizes) - sum(comb(k, 2) for k in sizes) + gamma
        assert len(kept) == used + len(doubles)
        for fibre in fibres:
            for x in fibre:
                point_mass[x] += weight
            for x, y in combinations(fibre, 2):
                pair_mass[y - x] += weight
        for gap in doubles:
            bonus_mass[gap] += weight
        mass += weight
        occupied += weight * used
        surplus += weight * gamma
        extras += weight * len(doubles)
        peak = max(peak, len(doubles))
        repeated_gap_trials += any(count > 1 for count in doubles.values())
        trials += 1

    assert mass == expected_mass
    assert all(point_mass[x] == mass * b * h for x in points)
    for d, r in gaps.items():
        assert pair_mass[d] == mass * b * h**2 * r
        assert bonus_mass[d] <= min(pair_mass[d], Q(mass, m))
    base = b * (n * h - comb(n, 2) * h**2)
    spectrum = sum(r * gap_weight(b, r) for r in gaps.values())
    lower = base + b * h**2 * spectrum
    mean_lift = Q(occupied + extras, mass)
    assert occupied == mass * base + surplus
    assert mean_lift >= lower >= energy_bound(n, additive_energy(points), b, h)
    print(f"{name}: {trials:,} lifts checked, exact mean size {mean_lift},"
          f" lower bound {lower}, largest number of doubled fibres {peak}")
    return peak, repeated_gap_trials


def check_lifts():
    points, m, template = (0, 1, 3, 7, 8, 17), 7, (0, 1, 3)
    # The Park map u=1, v=0, P=43 selects these fibres for t=0.
    kept, doubles = lift([(0, 7), (1, 8), (3, 17)])
    assert doubles == {7: 2, 14: 1}
    assert set(kept) == {0, 1, 3, 7, 17} and is_sidon(kept)
    assert not is_sidon(points) and 0 + 8 == 1 + 7
    ruzsa_template, ruzsa_modulus = ruzsa(3)
    for a, modulus, s, prime in (
        (points, m, template, 43),
        (tuple(range(-5, 7)), ruzsa_modulus, ruzsa_template, 29),
    ):
        peak, repeats = check_law(
            f"Prime field P={prime}, m={modulus}", a, modulus, s, Q(prime // (2 * modulus), prime),
            field_outcomes(a, modulus, s, prime), prime**2 * modulus,
        )
        if a == points:
            assert peak >= 2 and repeats > 0

    for a in ((0, 1, 2, 3), (-1, 0, 2, 3, 4)):
        check_law("Haar phases, m=3", a, 3, (0, 1), Q(1, 6),
                  torus_outcomes(a, 3, (0, 1)), 1)


def check_constants():
    c = Q(3, 4)
    assert (Q(1, 2) - 1 / (8 * c))**2 / c == Q(4, 27)
    assert 1 / (64 * c**3) == Q(1, 27)  # Square of the coefficient of the weighted gain.
    scale = 10**12
    root = isqrt(3 * scale**2)
    lo, hi = Q(root, scale), Q(root + 1, scale)
    assert lo**2 < 3 < hi**2
    n, q = 10**6, 863
    assert all(q % i for i in range(2, isqrt(q) + 1))
    b, m = q - 1, q * (q - 1)
    h = Q(1, 2 * m)
    assert ceil(b * (n * h - comb(n, 2) * h**2)) == 385
    for cap, limit_floor, guaranteed in ((14, 39494150, 395), (100, 38652464, 387)):
        lower = 2 / (3 * hi) + 1 / (9 * hi + 6 * cap)
        upper = 2 / (3 * lo) + 1 / (9 * lo + 6 * cap)
        assert limit_floor < lower * 10**8 < upper * 10**8 < limit_floor + 1
        bound = energy_bound(n, cap * n**2 * isqrt(n), b, h)
        assert guaranteed - 1 < bound <= guaranteed
        print(f"C={cap}: limiting coefficient {limit_floor / 10**8:.8f}...,"
              f" finite bound {float(bound):.8f}, guarantees {guaranteed}")


def check_families():
    for n, length in ((8, 3), (17, 11), (37, 25)):
        interval = tuple(range(1, length + 1))
        points = interval + tuple(3 * length * 2**i for i in range(n))
        counts = gap_counts(points)
        assert all(r == 1 for d, r in counts.items() if d >= length)
        simple_pairs = comb(len(points), 2) - comb(length, 2)
        assert sum(r for d, r in counts.items() if d >= length) == simple_pairs
        expected = len(points)**2 + 2 * (sum(j**2 for j in range(1, length)) + simple_pairs)
        assert additive_energy(points) == expected

    for k in range(2, 8):
        length = k**2
        packed = {2 * length * 2**i + j: i * length + j for i in range(k) for j in range(length)}
        counts = gap_counts(packed)
        assert len(counts) == length - 1 + comb(k, 2) * (2 * length - 1)
        assert 3 * additive_energy(packed) == (2 * k**2 - k) * (2 * length**3 + length)
        sums = {}
        for x, y in combinations_with_replacement(packed, 2):
            image_sum = packed[x] + packed[y]
            assert sums.setdefault(x + y, image_sum) == image_sum
    template, m = ruzsa(17)
    assert m <= len(packed) and is_sidon(template, m)
    witness = [x for x, image in packed.items() if image in template]
    assert len(witness) == 16 and is_sidon(witness)
    print("Mixed family and six block families verified, including a 16-point pullback for k=7")


if __name__ == "__main__":
    check_translates()
    check_lifts()
    check_constants()
    check_families()
