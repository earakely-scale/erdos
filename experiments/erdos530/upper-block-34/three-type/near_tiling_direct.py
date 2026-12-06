"""Independent enumeration with explicit X candidates and direct set unions."""

from collections import Counter, defaultdict
from itertools import combinations
import sys


def bitset(values):
    return sum(1 << v for v in set(values))


def direct_count(k):
    n = 3 * k * k
    universe = (1 << n) - 1
    catalog = {}
    by_difference = defaultdict(list)
    for s in combinations(range(n), k):
        gaps = {(p - q) % n for p in s for q in s if p != q}
        if len(gaps) != k * (k - 1):
            continue
        sums = {(p + q) % n for p in s for q in s}
        data = bitset(gaps), bitset(sums), bitset(s)
        catalog[s] = data
        by_difference[data[0]].append(s)

    counts = Counter()
    anchored = 0
    checked = 0
    for a, (da, aa, _) in catalog.items():
        if a[0] != 0:
            continue
        # Only translations are used. Select the least translate containing zero.
        translates = {tuple(sorted((p - t) % n for p in a)) for t in a}
        if a != min(translates):
            continue
        anchored += 1
        off_a = bitset((p + q) % n for p, q in combinations(a, 2))
        allowed_at = []
        for y in range(n):
            allowed_at.append(bitset(x for x in range(n)
                                     if not (da & (1 << ((x - y) % n)))
                                     and not (aa & (1 << ((x + y) % n)))))

        # Enumerate Y first. The X search works in the n-point residue space.
        for dy, ys in by_difference.items():
            if da & dy:
                continue
            used_gaps = da | dy
            for y in ys:
                allowed = universe
                for p in y:
                    allowed &= allowed_at[p]
                if allowed.bit_count() < k:
                    continue
                if k <= 3:
                    # Visit every Sidon X; direct scan without a field of candidate-set IDs.
                    xs = catalog
                else:
                    points = [j for j in range(n) if allowed & (1 << j)]
                    xs = combinations(points, k)
                for x in xs:
                    data = catalog.get(x)
                    if data is None:
                        continue
                    dx, xx, support = data
                    if dx & used_gaps or xx & off_a or support & ~allowed:
                        continue
                    coverage = {(p - q) % n for p in x for q in a}
                    coverage.update((q - p) % n for p in x for q in a)
                    coverage.update((p - q) % n for p in y for q in a)
                    counts[len(coverage)] += n
                    checked += 1
    # A nonzero translation fixing a Sidon set would repeat a directed gap.
    assert n * anchored == len(catalog)
    assert sum(counts.values()) == n * checked
    return counts


if __name__ == "__main__":
    expected = {
        2: {9: 3072, 10: 1344, 11: 864},
        3: {21: 22842, 22: 35964, 23: 45198, 24: 26244},
        4: {37: 1536, 38: 1536, 39: 3072, 41: 3072},
    }
    sizes = list(map(int, sys.argv[1:])) or [2, 3, 4]
    for size in sizes:
        if size not in (2, 3, 4):
            raise SystemExit("choose k in {2,3,4}")
        counts = direct_count(size)
        assert counts == expected[size], (size, counts)
        print(f"k={size}, labelled triples by coverage: {sorted(counts.items())}", flush=True)
