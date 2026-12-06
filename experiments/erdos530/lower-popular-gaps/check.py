"""Exact checks for popular differences and finite Freiman models in NOTES.md."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
from pathlib import Path
from random import Random
from runpy import run_path


EXPERIMENTS = Path(__file__).resolve().parents[1]
prior = run_path(str(EXPERIMENTS / "lower-low-energy" / "check_differences.py"))
is_sidon = prior["is_sidon"]
additive_energy = prior["additive_energy"]
interval_energy = run_path(str(EXPERIMENTS / "lower-low-energy" / "check.py"))["interval_energy"]
next_prime = run_path(str(EXPERIMENTS / "lower-hunt" / "hosts.py"))["next_prime"]


def row_label(i, q):
    return 2 * q * i + i**2 % q


def integer_point(point, b, q):
    i, x, y = point
    radix = 2 * b - 1
    return radix**2 * row_label(i, q) + radix * y + x


def faithful_cell(point, q, prime):
    i, x, y = point
    return ((prime * i // q + x) % prime,
            (prime * (i**2 % q) // q + y) % prime)


def offset_tail(b, threshold):
    """Number of offset gaps and of ordered pairs at multiplicity >= threshold."""
    gaps = pairs = 0
    for height in range(1, b + 1):
        low = max(1, (threshold + height - 1) // height)
        if low > b:
            continue
        signs = 1 if height == b else 2
        gaps += signs * (2 * (b - low) + 1)
        pairs += signs * height * (b**2 - low * (low - 1))
    return gaps, pairs


def census_and_models():
    tested_pairs = 0
    for k, b in product(range(2, 10), range(1, 6)):
        q = next_prime(k)
        prime = next_prime(2 * b * q)
        radix = 2 * b - 1
        coordinates = list(product(range(k), range(b), range(b)))
        points = [integer_point(point, b, q) for point in coordinates]
        cells = [faithful_cell(point, q, prime) for point in coordinates]
        n = k * b**2
        assert len(set(points)) == len(set(cells)) == n
        assert max(points) < 2 * q * k * radix**2

        row_gaps = Counter(row_label(i, q) - row_label(j, q)
                           for i, j in product(range(k), repeat=2))
        assert row_gaps.pop(0) == k
        assert len(row_gaps) == k * (k - 1) and set(row_gaps.values()) == {1}
        row_gaps[0] = k
        offsets = range(1 - b, b)
        predicted = {
            radix**2 * d + radix * v + u: count * (b - abs(u)) * (b - abs(v))
            for d, count in row_gaps.items() for u, v in product(offsets, repeat=2)
        }
        observed = Counter(x - y for x, y in product(points, repeat=2))
        assert observed == predicted
        assert len(observed) == (k * (k - 1) + 1) * radix**2
        assert additive_energy(points) == sum(h**2 for h in observed.values())
        assert sum(h**2 for h in observed.values()) == (2 * k**2 - k) * interval_energy(b)**2
        top_mass = 0
        for labels, height in enumerate(sorted(observed.values(), reverse=True), 1):
            top_mass += height
            assert top_mass <= n**2 // k + labels * b**2

        t = isqrt(k)
        if t**2 == k and b % t == 0:
            u = b // t
            popular = {d for d, count in observed.items() if count**2 >= u * n}
            lost = sum(count for d, count in observed.items() if d not in popular)
            assert lost**2 <= len(observed)**2 * u * n
            margin = next(j for j in range(1, b + 1) if u * j**4 >= b**4)
            assert len(popular) >= len(row_gaps) * (2 * (b - margin) + 1)**2
            double = {a + c for a in popular for c in popular}
            fourfold = {a - c for a in double for c in double}
            interval = 2 * q * k * radix**2
            assert len(double) <= 4 * interval - 3
            assert len(fourfold) <= 8 * interval - 7

        # A map in each direction checks both implications for all equal sums.
        forward, reverse = {}, {}
        for a, c in combinations_with_replacement(range(n), 2):
            source = points[a] + points[c]
            target = ((cells[a][0] + cells[c][0]) % prime,
                      (cells[a][1] + cells[c][1]) % prime)
            assert forward.setdefault(source, target) == target
            assert reverse.setdefault(target, source) == source
            tested_pairs += 1

        heights = [(b - abs(u)) * (b - abs(v)) for u, v in product(offsets, repeat=2)]
        for threshold in range(b**2 + 2):
            retained = [h for h in heights if h >= threshold]
            assert offset_tail(b, threshold) == (len(retained), sum(retained))
    print(f"40 gap histograms and energies, {tested_pairs:,} unordered pairs in two-way models")


def arbitrary_maps_and_pairs():
    cases = 0
    for points in ((0, 1, 2), (0, 1, 3)):
        energy = additive_energy(points)
        pairs = list(product(range(len(points)), repeat=2))
        source_counts = Counter(points[a] - points[b] for a, b in pairs)
        by_size = sorted(source_counts.values(), reverse=True)
        for modulus in (2, 3):
            for values in product(range(modulus), repeat=len(points)):
                for mask in range(1, 1 << len(pairs)):
                    bins = defaultdict(Counter)
                    for j, (a, b) in enumerate(pairs):
                        if mask & (1 << j):
                            bins[(values[a] - values[b]) % modulus][points[a] - points[b]] += 1
                    edges = mask.bit_count()
                    target_equalities = sum(sum(counts.values())**2 for counts in bins.values())
                    genuine = sum(h**2 for counts in bins.values() for h in counts.values())
                    assert genuine <= energy
                    assert edges**2 <= modulus * target_equalities
                    assert genuine * edges**2 <= modulus * energy * target_equalities
                    for list_size in (1, 2):
                        hits = sum(sum(h for _, h in counts.most_common(list_size))
                                   for counts in bins.values())
                        capacity = list_size * modulus
                        assert hits <= sum(by_size[:capacity])
                        assert hits**2 <= capacity * energy
                    cases += 1
    print(f"{cases:,} choices of a map and a nonempty graph of ordered pairs, list sizes 1 and 2")


def row_origin_moments():
    outcomes = 0
    for p, h in ((3, 0), (5, 1)):
        cells = list(product(range(p), repeat=2))
        window = list(product(range(-h, h + 1), repeat=2))
        histograms = {g: Counter() for g in cells}
        # A common translation cancels from the four bipartite differences.
        for second, first_right, second_right in product(cells, repeat=3):
            hits = Counter(
                ((x - u + dx) % p, (y - v + dy) % p)
                for x, y in ((0, 0), second) for u, v in (first_right, second_right)
                for dx, dy in window
            )
            for g in cells:
                histograms[g][hits[g]] += 1
        weight = F(len(window), p**2)
        mean = 4 * weight
        var = mean * (1 - weight)
        for histogram in histograms.values():
            total = sum(histogram.values())
            assert total == (p**2)**3
            assert sum(x * count for x, count in histogram.items()) == total * mean
            assert sum((x - mean)**2 * count for x, count in histogram.items()) == total * var
            for limit in (1, 2):
                if mean > limit - 1:
                    bad = sum(count for x, count in histogram.items() if x < limit)
                    assert bad * (mean - limit + 1)**2 <= total * var
            outcomes += total
    print(f"Row-origin mean and variance on {outcomes:,} outcomes")


def row_decoders():
    rng = Random(530)
    cases = 0
    for t, b, p in ((4, 4, 11), (5, 5, 17)):
        k, h = t**2, 1
        q = next_prime(k)
        n = k * b**2
        starts = list(product(range(0, p, b), repeat=2))
        split = (k + len(starts)) // 2
        left, right = range(len(starts), split), range(split, k)
        for _ in range(3):
            origins = starts + [(rng.randrange(p), rng.randrange(p))
                                for _ in range(k - len(starts))]
            points = [(integer_point((i, x, y), b, q),
                       (origins[i][0] + x) % p, (origins[i][1] + y) % p)
                      for i, x, y in product(range(k), range(b), range(b))]
            assert len({(x, y) for _, x, y in points}) == p**2
            all_counts = defaultdict(Counter)
            forward = {}
            for a, x, y in points:
                for c, v, w in points:
                    g = ((x - v) % p, (y - w) % p)
                    assert forward.setdefault(a - c, g) == g
                    all_counts[g][a - c] += 1

            radix = 2 * b - 1
            central = {(v % p, w % p): v + radix * w
                       for v, w in product(range(1 - b, b), repeat=2)}
            within = sum(all_counts[g][d] for g, d in central.items())
            assert len(central) == radix**2 and within == n**2 // k
            candidates = defaultdict(list)
            for i, j in product(left, right):
                row_gap = row_label(i, q) - row_label(j, q)
                for v, w in product(range(-h, h + 1), repeat=2):
                    g = ((origins[i][0] - origins[j][0] + v) % p,
                         (origins[i][1] - origins[j][1] + w) % p)
                    candidates[g].append(radix**2 * row_gap + radix * w + v)

            for limit in (1, 2):
                good = [g for g, ds in candidates.items() if g not in central and len(ds) >= limit]
                recovered = within
                for g in good:
                    selected = candidates[g][:limit]
                    assert len(set(selected)) == limit
                    recovered += sum(all_counts[g][d] for d in selected)
                optimum = sum(sum(v for _, v in counts.most_common(limit))
                              for counts in all_counts.values())
                assert within + len(good) * limit * (b - h)**2 <= recovered <= optimum
                assert optimum <= within + limit * p**2 * b**2
                cases += 1
    print(f"Surjective row maps and explicit decoder scores for {cases} map/list choices")


def plane_sections():
    for t, b, prime in ((2, 2, 3), (2, 4, 7), (3, 5, 13), (4, 8, 29)):
        k = t**2
        q = next_prime(k)
        section = {}
        symbols = set()
        for i, x, y in product(range(k), range(b), range(b)):
            a, c = divmod(i, t)
            symbols.add((a % prime, c % prime, x % prime, y % prime))
            h, j = a * b + x, c * b + y
            if h < prime and j < prime:
                section[h, j] = integer_point((i, x, y), b, q)
        assert len(symbols) == k * b**2
        assert len(section) == prime**2
        original_sums = {}
        target_counts = Counter()
        for (x, y), source in section.items():
            for (u, v), other in section.items():
                target = ((x + u) % prime, (y + v) % prime)
                assert original_sums.setdefault(source + other, target) == target
                target_counts[target] += 1
        assert set(target_counts.values()) == {prime**2}
        assert sum(h**2 for h in target_counts.values()) == prime**6
        genuine = additive_energy(tuple(section.values()))
        assert genuine < prime**6
        assert genuine * (k * (k - 1) + 1) * (2 * b - 1)**2 >= prime**8
        assert genuine <= (2 * k**2 - k) * interval_energy(b)**2
        for shift in range(prime):
            witness = [section[x, (x**2 + shift) % prime] for x in range(prime)]
            assert is_sidon(witness)
        print(f"t={t}, b={b}, p={prime}: {genuine:,}/{prime**6:,} genuine ordered equalities,"
              f" {prime} Sidon lifts of size {prime}")


def windows():
    tested = 0
    for k, b in ((1, 3), (2, 2), (3, 2), (4, 2)):
        q = next_prime(k)
        points = list(product(range(k), range(b), range(b)))
        for size in range(len(points) + 1):
            for chosen in combinations(points, size):
                if not is_sidon([integer_point(point, b, q) for point in chosen]):
                    continue
                assert size**2 - k * size <= k * ((2 * b - 1)**2 - 1)
                for w in (1, 2, 3):
                    counts = Counter((i, x + h, y + j) for i, x, y in chosen
                                     for h, j in product(range(w), repeat=2))
                    second = sum(count**2 for count in counts.values())
                    assert sum(counts.values()) == size * w**2
                    assert second <= size * w**2 + w**4 - w**2
                    assert size**2 * w**4 <= k * (b + w - 1)**2 * second
                tested += 1
    print(f"Two-dimensional windows at three widths on {tested:,} Sidon subsets")


def constants():
    # log(2) = 2*atanh(1/3). Bound the omitted positive terms by a geometric series.
    terms = 12
    lo = sum(F(2, (2 * j + 1) * 3**(2 * j + 1)) for j in range(terms))
    hi = lo + F(9, 8) * F(2, (2 * terms + 1) * 3**(2 * terms + 1))
    assert F(1534, 10000) < (1 - hi) / 2 < (1 - lo) / 2 < F(1535, 10000)
    assert F(4034, 10000) < F(3, 4) - hi / 2 < F(3, 4) - lo / 2 < F(4035, 10000)

    t, b = 32, 32768
    k = t**2
    u = b // t
    n = k * b**2
    threshold = isqrt(u * n)
    assert n == 2**40 and threshold**2 == u * n and threshold == 32 * isqrt(n)
    half_gaps, half_pairs = offset_tail(b, b**2 // 2)
    assert F(1534, 10000) < F(half_gaps, (2 * b - 1)**2) < F(1535, 10000)
    assert F(4034, 10000) < F(half_pairs, b**4) < F(4035, 10000)
    cross_gaps, cross_pairs = offset_tail(b, threshold)
    same_gaps, same_pairs = offset_tail(b, (threshold + k - 1) // k)
    popular_gaps = k * (k - 1) * cross_gaps + same_gaps
    popular_pairs = k * (k - 1) * cross_pairs + k * same_pairs
    total_gaps = (k * (k - 1) + 1) * (2 * b - 1)**2
    assert 100 * popular_pairs > 99 * n**2

    q = next_prime(k)
    faithful_prime = next_prime(2 * b * q)
    p = next_prime(isqrt((3 * n - 1) // 4) + 1)
    assert 3 * n <= 4 * p**2 and p <= t * b
    recoverable = F(1, k) + F(p**2, k * n)
    assert recoverable < F(1, 580)
    energy = (2 * k**2 - k) * interval_energy(b)**2
    assert F(p**2 * energy, n**4) < F(1, 1500)
    assert total_gaps <= faithful_prime**2 < F(102, 100) * total_gaps
    interval = 2 * q * k * (2 * b - 1)**2
    assert 4 * interval < 10 * popular_gaps and 8 * interval < 20 * popular_gaps
    print(f"N={n:,}, threshold={threshold:,}: {popular_gaps:,}/{total_gaps:,} gaps,"
          f" {popular_pairs:,}/{n**2:,} ordered pairs popular")
    print(f"p={p:,}: one prediction per field-plane cell recovers < 1/580 of all pairs")
    print(f"q={q:,}, P={faithful_prime:,}: {total_gaps:,} <= P^2={faithful_prime**2:,}"
          " < 1.02 times the gap count")

    t, b = 10_000, 100_000
    k, n = t**2, (t * b)**2
    p = next_prime(isqrt((3 * n - 1) // 4) + 1)
    m = p**2
    free = k - ((p + b - 1) // b)**2
    half = free // 2
    h = isqrt(b**2 // t)
    mean = F(half * (free - half) * (2 * h + 1)**2, m)
    bad_fraction = (1 - F((2 * h + 1)**2, m)) / mean  # Chebyshev at list size one
    good_bins = m * (1 - bad_fraction) - (2 * b - 1)**2
    scaled_lower = 1 + k * good_bins * (b - h)**2 / n**2
    scaled_upper = 1 + F(m, n)
    assert F(173, 100) < scaled_lower <= scaled_upper < F(17501, 10000)
    assert scaled_lower > F(99, 100) * scaled_upper
    print(f"N={n:,}, p={p:,}: 1.73 < k times the optimal one-guess recovery < 1.7501")


if __name__ == "__main__":
    census_and_models()
    arbitrary_maps_and_pairs()
    row_origin_moments()
    row_decoders()
    plane_sections()
    windows()
    constants()
