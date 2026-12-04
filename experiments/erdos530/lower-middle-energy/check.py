"""Exact finite checks for the middle-energy Sidon bounds in NOTES.md."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import ceil, comb, gcd, isqrt, prod
from pathlib import Path
from runpy import run_path

EXPERIMENTS = Path(__file__).resolve().parents[1]
prior = run_path(str(EXPERIMENTS / "lower-low-energy" / "check_differences.py"))
additive_energy = prior["additive_energy"]
is_sidon = prior["is_sidon"]
ruzsa = prior["ruzsa"]


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def all_subsets(values):
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def check_window_bound():
    tested = 0
    for starts, length in [((8, 16, 32), 4), ((0, 6, 12), 3), ((0, 30), 5),
                           ((-2, 0, 4), 4)]:
        k = len(starts)
        # Assign each point to one row, also for the overlapping cover.
        coordinates = {x + j: (x, j) for x, j in product(starts, range(length))}
        for chosen in all_subsets(tuple(coordinates)):
            if not is_sidon(chosen):
                continue
            size = len(chosen)
            rows = [coordinates[a] for a in chosen]
            for width in range(1, length + 3):
                windows = Counter((x, j + offset) for x, j in rows for offset in range(width))
                second = sum(count**2 for count in windows.values())
                assert sum(windows.values()) == width * size
                assert (width * size)**2 <= k * (length + width - 1) * second
                assert second <= width * (size + width - 1)
            # Squared form of s <= sqrt(kL) + sqrt(ks).
            excess = max(0, size**2 - k * (length + size))
            assert excess**2 <= 4 * k**2 * length * size
            tested += 1
    print(f"Window second moment and upper bound on {tested:,} Sidon subsets")


def check_projections():
    configurations = lifts = 0
    # These include two labels equal modulo q, equal modulo m, and empty rows.
    for labels, length, q in [((-1, 2, 5), 3, 3), ((0, 1, 6), 3, 5),
                              ((0, 6), 6, 3), ((-2, 2, 5), 3, 5), ((0, 1), 2, 2)]:
        template, m = ruzsa(q) if q > 2 else ([0], 2)
        assert is_sidon(template, m) and length <= m
        translates = [[(v + shift) % m for v in template] for shift in range(m)]
        for chosen in all_subsets(list(product(labels, range(length)))):
            rows = {x: [j for a, j in chosen if a == x] for x in labels}
            predicted = 0
            for x, y in combinations(labels, 2):
                g = gcd(y - x, m)
                count_x = Counter(j % g for j in rows[x])
                count_y = Counter(j % g for j in rows[y])
                predicted += g * sum(n * count_y[r] for r, n in count_x.items())
                if len(rows[x]) == len(rows[y]) == length:
                    rem = length % g
                    assert g * sum(n**2 for n in count_x.values()) == length**2 + rem * (g - rem)

            collisions = total_occupied = total_lift = 0
            for slope in range(m):
                representatives = {}
                counts = Counter()
                for x, j in chosen:
                    residue = (slope * x + j) % m
                    representatives[residue] = 2 * length * x + j
                    counts[residue] += 1
                collisions += sum(comb(n, 2) for n in counts.values())
                total_occupied += len(representatives)
                for translate in translates:
                    lifted = [representatives[r] for r in translate if r in representatives]
                    assert is_sidon(lifted)
                    total_lift += len(lifted)
                    lifts += 1
            assert collisions == predicted
            assert total_occupied >= m * len(chosen) - predicted
            assert total_lift == (q - 1) * total_occupied
            if len({x % q for x in labels}) == len(labels):
                assert 2 * predicted <= (len(labels) - 1) * (length + q - 2) * len(chosen)
            configurations += 1
    print(f"Cyclic projection on {configurations:,} row subsets, {lifts:,} Sidon lifts")


def check_parabola():
    maps = lifts = 0
    for p in (3, 5):
        configurations = [[(0, 0), (1, 0), (0, 1), (1, 1)],
                          [(0, 0), (p, 0), (0, 1), (p + 1, 1)],
                          [(x, x % 2) for x in range(p + 2)]]
        template = [(r, r * r % p) for r in range(p)]
        # A horizontal translate of the parabola is unnecessary for averaging:
        # all vertical translates partition the plane.
        for points in configurations:
            representatives = {(x % p, y % p): (x, y) for x, y in points}
            d = len(representatives)
            collisions = occupied = total_lift = 0
            for a, b, c, e in product(range(p), repeat=4):
                chart = {}
                counts = Counter()
                for (x, y), (u, v) in representatives.items():
                    z = ((a * x + b * y) % p, (c * x + e * y) % p)
                    counts[z] += 1
                    chart[z] = 4 * p * v + u
                collisions += sum(comb(n, 2) for n in counts.values())
                occupied += len(chart)
                for t in range(p):
                    keys = [(r, (s + t) % p) for r, s in template]
                    subset = [chart[z] for z in keys if z in chart]
                    assert is_sidon(subset)
                    total_lift += len(subset)
                    lifts += 1
                maps += 1
            assert collisions == p**2 * comb(d, 2)
            assert occupied >= p**4 * d - collisions
            assert total_lift == occupied
    print(f"Parabolic projection on {maps:,} linear maps, {lifts:,} Sidon lifts")


def check_energy_and_primes():
    for k in range(2, 7):
        for labels in [tuple(2**i for i in range(k)), tuple(i * i for i in range(1, k + 1))]:
            length = k**2
            points = [2 * length * x + j for x, j in product(labels, range(length))]
            assert 3 * additive_energy(points) == additive_energy(labels) * (2 * length**3 + length)
            diffs = {x - y for x in labels for y in labels}
            assert len({a - b for a in points for b in points}) == len(diffs) * (2 * length - 1)
            if labels[0] == 1 and labels[1] == 2:
                assert additive_energy(labels) == 2 * k**2 - k
            # Each prime divisor can be charged once per congruent pair.
            primes = [q for q in range(5, 30) if is_prime(q)]
            prime_product = prod(q**(k - len({x % q for x in labels})) for q in primes)
            vandermonde = prod(y - x for x, y in combinations(labels, 2))
            assert vandermonde % prime_product == 0
    for size in range(2, 9):
        values = [i**2 for i in range(1, size + 1)]
        harmonic = sum(Fraction(1, j) for j in range(1, 2 * size + 1))
        assert additive_energy(values) <= size**2 * (1 + 16 * harmonic)
    # A carry-free integer model of T on two independent rational axes.
    for k in (2, 3, 4):
        length = k**2
        row = [2 * length * 2**i + j for i, j in product(range(k), range(length))]
        scale = 2 * max(row) + 1
        other = [scale * a for a in row]
        assert additive_energy(row + other) == 2 * additive_energy(row) + 4 * len(row)**2
        assert len({b - a for a in row for b in other}) == len(row)**2
    print("Block energies, difference supports, prime losses, square energy and two-axis examples checked")


def check_pair_interpolation():
    """Integrate the simultaneous progression and chosen-pair lift in (9)."""
    template = (0, 1)
    m, b = 3, len(template)
    families = cells = 0
    for points, parts, exhaustive in [
        (tuple(range(6)), ({0, 1, 2}, {3, 4, 5}), True),
        (tuple(range(9)), ({0, 2, 4, 6, 8}, {1, 3, 5, 7}), False),
    ]:
        allowed = [pair for pair in combinations(points, 2)
                   if not any(set(pair) <= part for part in parts)]
        triples = [triple for part in parts for triple in combinations(sorted(part), 3)
                   if triple[0] + triple[2] == 2 * triple[1]]
        phase_mass = Counter()
        for mass, fibres in prior["torus_outcomes"](points, m, template):
            phase_mass[tuple(map(tuple, fibres))] += mass
            cells += 1
        assert sum(phase_mass.values()) == 1
        patterns = []
        for fibres, mass in phase_mass.items():
            internal = sum(set(triple) <= set(f) for triple in triples for f in fibres)
            surplus = sum(comb(len(f) - 1, 2) for f in fibres if f)
            large = [edge for f in fibres if len(f) >= 3 for edge in combinations(f, 2)]
            doubles = [f for f in fibres if len(f) == 2]
            firsts = [f[0] for f in fibres if f]
            patterns.append((mass, internal, surplus, large, doubles, firsts))
        assert sum(x[0] * x[1] for x in patterns) == Fraction(b * len(triples), 8 * m**2)

        pair_families = all_subsets(allowed) if exhaustive else [
            allowed, [edge for edge in allowed if edge[1] - edge[0] == 1], [],
        ]
        for family in pair_families:
            family = set(family)
            counts = Counter(y - x for x, y in family)
            weights = {d: prior["gap_weight"](b, u) for d, u in counts.items()}
            spectrum = sum(u * weights[d] for d, u in counts.items())
            assert spectrum <= min(Fraction(len(family), 3), b * len(counts))
            if family:
                second = sum(u**2 for u in counts.values())
                mean = Fraction(second, len(family))
                assert spectrum >= len(family) / (3 + (mean - 1) / b)
            expected = 0
            for mass, internal, surplus, large, doubles, firsts in patterns:
                charged = sum(weights[y - x] for x, y in large if (x, y) in family)
                assert internal + charged <= surplus
                extras = {y - x: y for x, y in doubles if (x, y) in family}
                kept = firsts + list(extras.values())
                assert is_sidon(kept)
                expected += mass * len(kept)
            pairs = comb(len(points), 2)
            base = Fraction(len(points), 2 * m) - Fraction(pairs, 4 * m**2)
            estimate = base + Fraction(len(triples), 8 * m**2) + spectrum / Fraction(4 * m**2)
            assert expected >= b * estimate
            assert estimate <= Fraction(len(points), 2 * m) - Fraction(pairs, 24 * m**2)
            families += 1
    print(f"Joint bound on {families} pair families, exact integration over {cells:,} phase cells")


def check_obstruction():
    best = max(len(s) for s in all_subsets(tuple(range(8)))
               if not any(2 * b == a + c for a, b, c in combinations(s, 3)))
    assert best == 4
    for dim in (2, 3):
        spheres = {}
        for digits in product(range(8), repeat=dim):
            point = sum(d * 16**j for j, d in enumerate(digits))
            spheres.setdefault(sum(d * d for d in digits), []).append(point)
        sphere = max(spheres.values(), key=len)
        points = set(sphere)
        assert all((a + c) % 2 or (a + c) // 2 not in points for a, c in combinations(sphere, 2))
        assert len(sphere) * (49 * dim + 1) >= 8**dim
        energy = additive_energy(sphere)
        assert len(sphere)**4 <= energy * (2 * 16**dim)
        assert energy <= 344**dim
        chart = {x: tuple((x // 16**j) % 16 for j in range(dim)) for x in sphere}
        assert len(set(chart.values())) == len(sphere)
        sums = {}
        for x, y in combinations_with_replacement(sphere, 2):
            vector = tuple((a + b) % 11 for a, b in zip(chart[x], chart[y]))
            assert sums.setdefault(x + y, vector) == vector
        # Constants and the identity already span two maps on the enlarged input.
        if dim == 2:
            h = 4**dim
            rigid = sorted(points | set(range(h + 1)) | {h * j for j in range(h + 1)})
            assert freiman_rank(rigid, 7) == 2
            assert len({x % 7 for x in rigid}) == 7
    print("AP-free bound on eight sites, digit spheres and the added affine constraints checked")


def freiman_rank(points, p):
    """Dimension of scalar sum-preserving maps, by elimination modulo p."""
    first_pair = {}
    basis = {}
    for i, j in combinations_with_replacement(range(len(points)), 2):
        key = points[i] + points[j]
        if key not in first_pair:
            first_pair[key] = (i, j)
            continue
        row = [0] * len(points)
        a, b = first_pair[key]
        for index, sign in ((i, 1), (j, 1), (a, -1), (b, -1)):
            row[index] += sign
        for column in range(len(points)):
            pivot = row[column] % p
            if not pivot:
                continue
            if column not in basis:
                inverse = pow(pivot, -1, p)
                basis[column] = [n * inverse % p for n in row]
                break
            row = [(n - pivot * v) % p for n, v in zip(row, basis[column])]
    return len(points) - len(basis)


def finite_examples():
    k = 100
    length = k**2
    n = k * length
    q = 997
    assert is_prime(q) and q * (q - 1) <= n
    template, _ = ruzsa(q)
    binary = [2 * length * 2**(x // length) + x % length for x in template]
    assert len(binary) == 996 and is_sidon(binary)
    root = isqrt(n)
    assert root**2 == n
    # The positive root of (s - sqrt(N))^2 <= k s lies between 1370 and 1371.
    assert (1370 - root)**2 <= k * 1370 and (1371 - root)**2 > k * 1371
    print("Binary blocks, N=1,000,000: checked 996-point witness, upper bound 1,370")

    q = 1223
    assert is_prime(q)
    m = q * (q - 1)
    labels = [i * i for i in range(1, k + 1)]
    assert len({x % q for x in labels}) == k
    surplus = 0
    for x, y in combinations(labels, 2):
        g = gcd(y - x, m)
        r = length % g
        surplus += r * (g - r)
    lower = Fraction(n * m - comb(k, 2) * length**2 - surplus, q * m)
    assert 546 < lower <= 547
    print(f"Square rows, q={q}: exact projected lower bound {lower} (ceiling {ceil(lower)})")

    step = 3 * length // (4 * k)
    starts = [step * (x - 1) for x in labels]
    span = starts[-1] + length
    occupied = length + sum(min(length, y - x) for x, y in zip(starts, starts[1:]))
    q = next(p for p in range(isqrt(span), span + 2) if p * (p - 1) >= span and is_prime(p))
    template, m = ruzsa(q)
    target = (occupied + q - 1) // q
    for shift in range(m):
        lifted = []
        for residue in template:
            v = (residue + shift) % m
            i = bisect_right(starts, v) - 1
            if i >= 0 and v - starts[i] < length:
                lifted.append(2 * length * labels[i] + v - starts[i])
        if len(lifted) >= target:
            assert is_sidon(lifted)
            break
    else:
        raise AssertionError("translate average failed")
    print(f"Square rows, integer projection: span {span:,}, occupied {occupied:,}, "
          f"q={q}, guaranteed {target}, checked {len(lifted)} points at shift {shift}")


def check_constants():
    # Coefficients squared, evaluated without rounding square roots.
    park_sq = Fraction(4, 27)
    target_ratio = Fraction(3, 2)
    for density in [Fraction(1, 2), Fraction(4, 5), Fraction(1)]:
        row_sq = density * (1 - 1 / (2 * target_ratio))**2 / target_ratio
        assert row_sq == 2 * density * park_sq
        c = target_ratio * density
        parabola_sq = (density - density**2 / (2 * c))**2 / c
        assert parabola_sq == row_sq
    slope = Fraction(3, 4)
    occupied = 1 - 1 / (4 * slope)
    assert occupied**2 / slope == 4 * park_sq
    # Exact maximum of the positive baseline over all limiting modulus ratios.
    for c in (Fraction(j, 24) for j in range(6, 97)):
        baseline_sq = (4 * c - 1)**2 / (64 * c**3)
        deficit = (4 * c - 3)**2 * (16 * c - 3) / (1728 * c**3)
        assert park_sq - baseline_sq == deficit and deficit >= 0
        assert (deficit == 0) == (c == slope)
    for epsilon in [Fraction(0), Fraction(1, 32), Fraction(1, 8), Fraction(1, 4)]:
        t = Fraction(1, 2) + epsilon
        fixed_prime_sq = (t - t**2 / (2 * slope))**2 / slope
        assert fixed_prime_sq == park_sq * (1 + epsilon - 2 * epsilon**2)**2
    # Equation (9) with a 250,000-point core and no bound on outside energy.
    n, core, q = 10**6, 250000, 863
    b, m = q - 1, q * (q - 1)
    pairs = comb(core, 2)
    second_cap = Fraction(10 * core**2 * isqrt(core) - core**2, 2)
    jensen = pairs / (3 + (second_cap / pairs - 1) / b)
    base = b * (Fraction(n, 2 * m) - Fraction(comb(n, 2), 4 * m**2))
    guaranteed = base + b * jensen / (4 * m**2)
    assert ceil(base) == 385 and ceil(guaranteed) == 387
    print(f"Quarter-size core at C=10: finite bound {float(guaranteed):.8f}, guarantees {ceil(guaranteed)}")
    print("Squared limiting coefficients: Park 4/27, full rows 8/27, square rows 16/27")


if __name__ == "__main__":
    check_window_bound()
    check_projections()
    check_parabola()
    check_energy_and_primes()
    check_pair_interpolation()
    check_obstruction()
    finite_examples()
    check_constants()
