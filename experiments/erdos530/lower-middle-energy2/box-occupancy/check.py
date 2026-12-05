"""Exact tests for the projection bound and its two digit-box applications."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb
from pathlib import Path
from runpy import run_path

PRIOR = run_path(str(Path(__file__).resolve().parents[2] / "lower-middle-energy" / "check.py"))


def occupancy_bound(n, p, m):
    """Lower bound for the mean number of occupied points of the plane."""
    return n - F(comb(n, 2), p**2) + F(3 * comb(n, 3), p**4) / (m + F(n - 3, p**2))


def triple_span(triple, p):
    a, b, c = triple
    return {
        tuple((x + s * (y - x) + t * (z - x)) % p for x, y, z in zip(a, b, c))
        for s, t in product(range(p), repeat=2)
    }


def profiles(total, minimum=1):
    """The integer partitions of total, listed in nondecreasing order."""
    if total == 0:
        yield ()
        return
    for size in range(minimum, total + 1):
        for rest in profiles(total - size, size):
            yield (size,) + rest


def check_fibre_profiles():
    for k in range(1, 25):
        assert comb(k - 1, 2) * (3 * comb(k, 3) + 4 * comb(k, 4)) == 3 * comb(k, 3)**2
    count = 0
    for n in range(25):
        for sizes in profiles(n):
            pairs, triples, quads = (sum(comb(k, j) for k in sizes) for j in (2, 3, 4))
            surplus = len(sizes) - n + pairs
            assert surplus == sum(comb(k - 1, 2) for k in sizes)
            assert surplus * (3 * triples + 4 * quads) >= 3 * triples**2
            count += 1
    print(f"{count:,} fibre-size profiles with total at most 24")


def check_all_maps(points, p, dimension, report=False, expected_profile=None):
    """Compare all linear projections with conditional counts from actual affine spans."""
    n = len(points)
    encodings = [sum(x * (2 * p)**i for i, x in enumerate(a)) for a in points]
    forms = [
        [sum(u * x for u, x in zip(coefs, a)) % p for a in points]
        for coefs in product(range(p), repeat=dimension)
    ]
    occupied = pairs = triples = quadruples = lifts = 0
    most_selected = 0
    for first, second in product(forms, repeat=2):
        labels = list(zip(first, second))
        sizes = Counter(labels).values()
        o = len(sizes)
        c2, c3, c4 = (sum(comb(k, j) for k in sizes) for j in (2, 3, 4))
        surplus = o - n + c2
        assert surplus == sum(comb(k - 1, 2) for k in sizes)
        assert surplus * (3 * c3 + 4 * c4) >= 3 * c3**2
        occupied += o
        pairs += c2
        triples += c3
        quadruples += c4

        # Pick one integer per image. Vertical translates of the parabola partition the plane.
        parts = [[] for _ in range(p)]
        for (x, y), a in dict(zip(labels, encodings)).items():
            parts[(y - x * x) % p].append(a)
        assert sum(map(len, parts)) == o
        assert all(PRIOR["is_sidon"](part) for part in parts)
        most_selected = max(most_selected, max(map(len, parts)))
        lifts += p

    maps = len(forms)**2
    assert p**2 * pairs == maps * comb(n, 2)
    assert p * most_selected * maps >= occupied
    if n >= 3:
        expected_triples = expected_ordered_extras = F(0)
        span_counts = Counter()
        for triple in combinations(points, 3):
            span = triple_span(triple, p)
            inside = len(span.intersection(points))
            hit = F(1, len(span)**2)
            span_counts[inside] += 1
            expected_triples += hit
            expected_ordered_extras += hit * (inside - 3 + F(n - inside, p**2))
        m = max(span_counts)
        assert triples == maps * expected_triples
        assert 4 * quadruples == maps * expected_ordered_extras
        total_surplus = occupied - maps * n + pairs
        assert total_surplus * (3 * triples + 4 * quadruples) >= 3 * triples**2
        assert F(occupied, maps) >= occupancy_bound(n, p, m)
        if report:
            print(f"F_{p}^{dimension}, n={n}, M={m}: mean occupied {F(occupied, maps)}, "
                  f"lower bound {occupancy_bound(n, p, m)}")
        if expected_profile is not None:
            means = tuple(F(total, maps) for total in (pairs, triples, quadruples))
            assert (means, span_counts) == expected_profile
            print(f"Mean pairs {means[0]}, triples {means[1]}, quadruples {means[2]} over {maps} maps. "
                  f"Triples by span intersection {dict(sorted(span_counts.items()))}.")
    return maps, lifts


def check_projections():
    plane = tuple(product(range(3), repeat=2))
    counts = [check_all_maps(s, 3, 2) for s in PRIOR["all_subsets"](plane)]
    # A full plane plus a point outside it has three different triple-span sizes.
    plane_plus_point = tuple((x, y, 0) for x, y in plane) + ((0, 0, 1),)
    counts.append(check_all_maps(plane_plus_point, 3, 3, report=True,
                                 expected_profile=((5, F(8, 3), F(146, 81)), {3: 12, 4: 36, 9: 72})))
    # A line with off-line points, and the field parabola.
    for case in [
        (tuple((x, 0, 0) for x in range(5)) + ((0, 1, 0), (0, 0, 1), (1, 1, 1)), 5, 3),
        (tuple((x, x * x % 7) for x in range(7)), 7, 2),
    ]:
        counts.append(check_all_maps(*case, report=True))
    print(f"{len(counts)} point sets, {sum(row[0] for row in counts):,} projections, "
          f"{sum(row[1] for row in counts):,} Sidon pullbacks")


def check_scalar_parabola():
    """Reproduce the October report's scalar example with a large exceptional fibre."""
    cases = 0
    for p in (3, 5, 7, 11):
        for n in range(1, p + 1):
            nonempty = sum(
                any((u*x + v*x*x + t) % p == 0 for x in range(n))
                for u, v, t in product(range(p), repeat=3)
            )
            assert nonempty == n*p**2 - p*comb(n, 2) + comb(n - 1, 2)
            cases += 1
    print(f"Scalar parabola probability checked for {cases} choices of (p,n)")


def check_digit_planes():
    """Compute intersections on small boxes and all three-dimensional levels modulo 101."""
    for side, dimension in [(8, 1), (3, 3)]:
        box = tuple(product(range(side), repeat=dimension))
        maximum = max(len(triple_span(s, 11).intersection(box)) for s in combinations(box, 3))
        assert maximum == side**min(dimension, 2)
        print(f"F_11, box of side {side} in dimension {dimension}: M={maximum}")
    square = set(product(range(8), repeat=2))
    assert len(square.intersection(triple_span(((0, 0), (0, 7), (7, 0)), 11))) == len(square) == 64
    print("F_11, box of side 8 in dimension 2: M=64")

    p = 101
    levels = {}
    for a in product(range(8), repeat=3):
        levels.setdefault(sum(x*x for x in a), []).append(a)
    count = largest = 0
    for points in levels.values():
        for a, b, c in combinations(points, 3):
            u = [y - x for x, y in zip(a, b)]
            v = [z - x for x, z in zip(a, c)]
            normal = (u[1] * v[2] - u[2] * v[1],
                      u[2] * v[0] - u[0] * v[2],
                      u[0] * v[1] - u[1] * v[0])
            assert any(entry % p for entry in normal)
            in_plane = sum(
                sum(h*(y - x) for h, x, y in zip(normal, a, d)) % p == 0 for d in points
            )
            assert 3 <= in_plane <= 16
            largest = max(largest, in_plane)
            count += 1
    print(f"F_101 digit levels in dimension 3: {count:,} triple planes, maximum {largest} points")


def check_constants():
    a, b = F(7, 6), F(9, 7)
    assert F(457, 500) * b - a == F(89, 10500)
    for m, target, expected in [
        (64, F(49, 90), [F(3030, 5551), F(25655, 47097)]),
        (16, F(11, 20), [F(114, 205), F(6671, 12105)]),
    ]:
        endpoints = []
        for t in (a, b):
            pair_term = 1/t - 1/(2 * t**3)
            correction = 1/(2 * t**3 * (m * t**2 + 1))
            endpoints.append(pair_term + correction)
            assert endpoints[-1] == 1/t - m/(2 * t * (m * t**2 + 1))
        assert endpoints == expected
        assert min(endpoints) > target and target**2 > F(8, 27)
        # This sign makes the finite-n correction nonnegative throughout the window.
        assert m*a**2 >= 2
        print(f"M={m}: endpoints {endpoints[0]}, {endpoints[1]}, "
              f"margin {min(endpoints)-target} over {target}")


def level_counts(r):
    """Coefficients of (sum_{j=0}^7 z^(j^2))^r."""
    counts = [1]
    for _ in range(r):
        updated = [0] * (len(counts) + 49)
        for t, count in enumerate(counts):
            for j in range(8):
                updated[t + j*j] += count
        counts = updated
    return counts


def check_augmented_level():
    # Cross-check the scaffold intersection formula by directly constructing two small boxes.
    for r in (2, 4):
        h = 4**r
        scaffold = set(range(h + 1)) | {h*j for j in range(h + 1)}
        assert len(scaffold) == 2*h
        half_counts = level_counts(r // 2)
        overlap = Counter()
        for a in product(range(8), repeat=r):
            if sum(x * 16**i for i, x in enumerate(a)) in scaffold:
                overlap[sum(x*x for x in a)] += 1
        for t in range(2, 49*r + 1):
            half = half_counts[t] if t < len(half_counts) else 0
            assert overlap[t] == 2*half

    r, p = 14, 206209
    counts = level_counts(r)
    n = max(counts)
    t = counts.index(n)
    assert sum(counts) == 8**r and 8**r <= (49*r + 1)*n
    assert (t, n) == (239, 28347923604)
    assert p > 98 and PRIOR["is_prime"](p)
    assert F(7, 6)**2 * n < p*p <= F(9, 7)**2 * n
    h = 4**r
    # For even r, H = 16^(r/2). Neither 0 nor H has squared digit sum t > 1.
    size_augmented = n + 2*h - 2*level_counts(r // 2)[t]
    pair_only = ceil((n - F(comb(n, 2), p**2)) / p)
    with_triples = ceil(occupancy_bound(n, p, 16) / p)
    assert (size_augmented, pair_only, with_triples) == (28884793466, 91649, 93482)
    assert 20**2 * with_triples**2 > 11**2 * size_augmented
    print(f"r={r}, t={t}, n={n:,}, N={size_augmented:,}, p={p}: "
          f"guaranteed {with_triples:,} (pair bound {pair_only:,})")


if __name__ == "__main__":
    check_fibre_profiles()
    check_projections()
    check_scalar_parabola()
    check_digit_planes()
    check_constants()
    check_augmented_level()
