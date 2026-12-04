"""Exact checks for the Sidon lower bound on sets of bounded doubling."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, gcd
from pathlib import Path
from runpy import run_path


EXPERIMENTS = Path(__file__).resolve().parents[1]
torus = run_path(str(EXPERIMENTS / "beyond2" / "triples.py"))
is_sidon = run_path(str(EXPERIMENTS / "lower-structured" / "check.py"))["is_sidon"]
ruzsa = run_path(str(EXPERIMENTS / "upper-stability" / "verify_independent.py"))["ruzsa"]


def progression_count(points):
    return sum(
        (a + c) % 2 == 0 and (a + c) // 2 in points
        for a, c in combinations(points, 2)
    )


def check_graph(points, pairs, progressions):
    """Build the edges and enumerate all triangles, including unintended ones."""
    left = defaultdict(set)
    right = defaultdict(set)
    outside = set()
    for a, b in pairs:
        x, z = b - a, b + a
        assert x not in left[b] and z not in right[b] and (x, z) not in outside
        left[b].add(x)
        right[b].add(z)
        outside.add((x, z))

    triangles = constant = 0
    for b in points:
        for x, z in product(left[b], right[b]):
            if (x, z) in outside:
                p, r = b - x, z - b
                assert (p + r) % 2 == 0
                assert {p, r, (p + r) // 2} <= points
                triangles += 1
                constant += p == r
    assert constant == len(pairs)
    assert len(pairs) <= triangles <= len(points) * (len(points) + 2 * progressions)
    return triangles


def check_energy_graph(points, sums, diffs, energy, progressions):
    """Find the common shift in Theorem 3 by counting the original quadruples."""
    n = len(points)
    alpha = Q(energy, 4 * n**3)
    popular_sums = {s for s, count in sums.items() if count >= alpha * n}
    popular_diffs = {d for d, count in diffs.items() if count >= alpha * n}
    assert max(len(popular_sums), len(popular_diffs)) <= n / alpha

    by_shift = Counter()
    for a, b, c in product(points, repeat=3):
        d = a + b - c
        if d not in points:
            continue
        if a + b in popular_sums and a - c in popular_diffs and a - d in popular_diffs:
            by_shift[a - d] += 1
    assert sum(by_shift.values()) >= alpha * n**3
    shift, kept = by_shift.most_common(1)[0]
    assert kept >= (alpha * n) ** 2
    left = {-e - shift for e in popular_diffs}
    pairs = [(a, b) for a, b in product(points, repeat=2)
             if b - a in left and b + a in popular_sums]
    assert len(pairs) >= kept
    check_graph(points, pairs, progressions)
    return len(pairs)


def check_short_model(points, sum_size):
    n = len(points)
    if n < 2 or 2 * sum_size >= 5 * n - 3:
        return False
    translated = {x - min(points) for x in points}
    step = gcd(*translated)
    normalized = {x // step for x in translated}
    span = max(normalized)
    residues = {x % span for x in normalized}
    residue_sums = {(x + y) % span for x, y in product(residues, repeat=2)}
    assert len(residues) == n - 1
    assert len(residue_sums) == span <= sum_size - n
    return True


def check_three_k_minus_four():
    """Enumerate each normalized integer set of diameter at most 19 once."""
    normalized = qualifying = beyond_old_range = 0
    for n in range(2, 21):
        for positive in combinations(range(1, 20), n - 1):
            if gcd(*positive) != 1:
                continue
            points = (0, *positive)
            span = points[-1]
            sum_size = len({a + b for a, b in combinations_with_replacement(points, 2)})
            assert sum_size >= min(n + span, 3 * n - 3), (points, sum_size)
            normalized += 1
            if sum_size <= 3 * n - 4:
                assert span <= sum_size - n
                qualifying += 1
                beyond_old_range += 2 * sum_size >= 5 * n - 3

    assert (normalized, qualifying, beyond_old_range) == (523709, 76439, 68861)
    print(f"Diameter at most 19: {normalized} normalized sets, {qualifying} in the"
          f" 3N-4 range, including {beyond_old_range} outside Proposition 4")

    points = (0, 1, 2, 4, 8)
    n = len(points)
    sum_size = len({a + b for a, b in combinations_with_replacement(points, 2)})
    bound = sum_size - n
    assert sum_size == 3 * n - 3 and bound == 7
    # Every model must preserve x+x = 0+2x for x = 1, 2, 4.
    fits = any(
        2 * one == zero + two and 2 * two == zero + four and 2 * four == zero + eight
        for zero, one, two, four, eight in permutations(range(bound + 1), n)
    )
    assert not fits
    print(f"Sharp example {points}: {sum_size} sums, no integer model in [0,{bound}]")


def check_finite_sets():
    graph_cases = short_cases = occupancy_cases = extra_triangles = 0
    for mask in range(1, 2**8):
        points = {i - 3 for i in range(8) if mask & (1 << i)}
        n = len(points)
        sums = Counter(a + b for a, b in product(points, repeat=2))
        diffs = Counter(a - b for a, b in product(points, repeat=2))
        energy = sum(r * r for r in sums.values())
        progressions = progression_count(points)
        conflicts = sum(a + d == b + c for a, b, c, d in combinations(sorted(points), 4))
        assert energy == sum(r * r for r in diffs.values())
        assert energy == 2 * n**2 - n + 4 * progressions + 8 * conflicts
        assert (n + 2 * progressions)**2 <= n * energy
        assert len(diffs) * n <= len(sums)**2

        pairs = list(product(points, repeat=2))
        extra_triangles += check_graph(points, pairs, progressions) - n**2
        check_energy_graph(points, sums, diffs, energy, progressions)
        graph_cases += 2
        short_cases += check_short_model(points, len(sums))

        for m in (1, 2, 3, 5):
            mean = torus["occupied_exact"](points, m)
            lower = Q(n, 2) - Q(n * (n - 1) - progressions, 8 * m)
            assert mean >= lower, (points, m, mean, lower)
            if n == 3 and progressions:
                assert mean == lower
            occupancy_cases += 1
    assert extra_triangles > 0
    print(f"{occupancy_cases} exact occupancy integrals on all nonempty subsets of eight sites")
    print(f"{graph_cases} triangle counts, including {extra_triangles} additional triangles"
          " in the full graphs")
    print(f"{short_cases} sets satisfying the finite small-sumset hypothesis")

    # Exercise removal of unpopular labels as well as the full small graphs.
    mixed = set(range(22)) | {100 * i**2 for i in range(1, 7)}
    sums = Counter(a + b for a, b in product(mixed, repeat=2))
    diffs = Counter(a - b for a, b in product(mixed, repeat=2))
    energy = sum(r * r for r in sums.values())
    kept = check_energy_graph(mixed, sums, diffs, energy, progression_count(mixed))
    assert 0 < kept < len(mixed)**2
    print(f"Popular sums and differences retain {kept} of {len(mixed)**2} designated triangles")


def check_constants():
    """Specify the tower by its exact initial value and iteration count."""
    for k in (Q(2), Q(9, 4), Q(5, 2), Q(4), Q(10)):
        c = ceil(1 + k + k**2)
        epsilon = Q(1, c**2)
        t = epsilon / 8
        lower_parts = ceil(4 / epsilon)
        log_argument = 100 / t**5
        assert log_argument.denominator == 1
        floor_log4 = (log_argument.numerator.bit_length() - 1) // 2
        assert 4**floor_log4 <= log_argument < 4**(floor_log4 + 1)
        initial = max(7, lower_parts, 1 + floor_log4)
        iterations = int(4 / t**5)
        assert iterations == 4 * (8 * c**2)**5
        # T(epsilon) = removal_factor / B_*^3 with B_* >= 1.
        removal_factor = (1 - epsilon / 4) * (epsilon / 16)**3
        assert 0 < removal_factor < Q(1, 2 * lower_parts**3)
        rho_factor = c**3 * removal_factor / 2
        kappa_factor = rho_factor / 6
        assert rho_factor < 1
        assert kappa_factor == (1 - epsilon / 4) / (49152 * c**3)
        assert kappa_factor**2 < rho_factor**2 / 27
        print(f"K={k}, C={c}, u_0={initial}, j={iterations}, "
              f"kappa=({kappa_factor})/B_*^3")

    threshold = 1 - Q(4, 27) / Q(77, 200)**2
    assert threshold == Q(83, 160083)
    assert Q(2, 3) > Q(4, 5)**2
    assert Q(1, 2) - Q(14, 128) == Q(25, 64) > Q(77, 200)
    # Exact squared coefficient after choosing m/N = 3(1-rho)/4.
    for rho in (Q(0), threshold, Q(1, 4)):
        c = 3 * (1 - rho) / 4
        squared = (Q(1, 2) - (1 - rho) / (8 * c))**2 / c
        assert squared == 4 / (27 * (1 - rho))
    for d in (1, 2, 5):
        for m in (1, 2, 7):
            assert torus["collision"](d, 2 * d, m) == Q(1, 8 * m)


def check_translates(model, q, *, at_boundary=False):
    """Check the integer Sidon witnesses and the exact cyclic average."""
    distant = {-10**9 - 144 * x for x in model}
    n = len(model)
    sum_size = len({a + b for a, b in product(distant, repeat=2)})
    if at_boundary:
        assert sum_size == 3 * n - 4 and max(model) == sum_size - n
        assert 2 * sum_size >= 5 * n - 3
    else:
        assert check_short_model(distant, sum_size)
    template, modulus = ruzsa(q)
    assert modulus >= sum_size - n + 1 and is_sidon(template, modulus)
    total = best = 0
    for shift in range(modulus):
        labels = {(a + shift) % modulus for a in template}
        witness = {-10**9 - 144 * x for x in model & labels}
        assert is_sidon(witness)
        total += len(witness)
        best = max(best, len(witness))
    assert Q(total, modulus) == Q(n, q) <= best
    print(f"Short model: N={n}, |A+A|={sum_size}, mean={Q(n, q)}, witness={best}")


def check_translate_example():
    dense = {x for x in range(131) if x % 9 != 2}
    check_translates(dense, 13)

    # Both the sumset threshold and the diameter bound hold with equality.
    for n, q in ((11, 5), (61, 13)):
        model = set(range(n - 1)) | {2 * n - 4}
        check_translates(model, q, at_boundary=True)


def check_digits():
    for h in range(1, 5):
        side = 3**h
        binary = {0: 0}
        for i in range(2 * h):
            binary.update({x + 3**i: y + 2**i for x, y in binary.items()})
        words = set(binary)
        anchors = set(range(side + 1)) | set(range(0, side**2 + 1, side))
        points = words | anchors
        n = len(points)
        word_sums = Counter(a + b for a, b in product(words, repeat=2))
        sums = Counter(a + b for a, b in product(points, repeat=2))
        energy = sum(r * r for r in sums.values())
        assert set(word_sums) == set(range(side**2))
        assert sum(r * r for r in word_sums.values()) == 36**h
        assert len(anchors) == 2 * side and len(words) == 4**h
        assert 36**h <= energy <= 36**h + 4 * len(anchors) * n**2
        assert progression_count(words) == 0
        for x in points:
            j, r = divmod(x, side)
            assert j * side in anchors and r in anchors
        assert set(binary.values()) == set(range(4**h))
        sum_image = {}
        for a, b in combinations_with_replacement(words, 2):
            image = binary[a] + binary[b]
            assert sum_image.setdefault(a + b, image) == image
        print(f"Digit example h={h}: N={n}, |A+A|={len(sums)}, "
              f"P(A)={progression_count(points)}, E(A)={energy}")


if __name__ == "__main__":
    check_constants()
    check_finite_sets()
    check_three_k_minus_four()
    check_translate_example()
    check_digits()
