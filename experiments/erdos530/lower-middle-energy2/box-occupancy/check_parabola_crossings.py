"""Exact graph-intersection and occupancy counts in small finite fields."""

import sys
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_parabola_union import field_tables


def graph_points(q, add, mul, f):
    """A bit for each point, in abscissa order on each graph."""
    field = range(q)
    return {(m, c): tuple(1 << (q * x + add[add[f[x]][mul[m][x]]][c]) for x in field)
            for m, c in product(field, repeat=2)}


def check_profile(q, f, tables):
    add, sub, mul = tables
    field = range(q)
    graphs = graph_points(q, add, mul, f)
    graph_masks = {key: sum(points) for key, points in graphs.items()}
    unions = {}
    for b in product(field, repeat=q):
        union = 0
        for n, d in enumerate(b):
            union |= graph_masks[n, d]
        unions[b] = union

    full = (1 << q) - 1
    for (m, c), points in graphs.items():
        other_slopes = [n for n in field if n != m]
        crossing = {}
        for n in other_slopes:
            for d in field:
                hits = [x for x in field if points[x] == graphs[n, d][x]]
                assert len(hits) == 1
                x = hits[0]
                assert add[c][mul[sub[m][n]][x]] == d
                crossing[n, d] = x

        selected = 0
        partial_law = Counter()
        records = set()
        for b, union in unions.items():
            # Intersect the actual graph with the geometric union.
            covered = sum(1 << x for x, point in enumerate(points) if point & union)
            if b[m] == c:
                assert covered == full
                selected += 1
                continue
            sites = tuple(crossing[n, b[n]] for n in other_slopes)
            assert covered == sum(1 << x for x in set(sites))
            partial_law[covered] += 1
            records.add((b[m], sites))

        assert selected == q ** (q - 1)
        assert len(records) == sum(partial_law.values()) == (q - 1) * q ** (q - 1)
        histogram = [0] * (q + 1)
        histogram[q] = selected
        for mask in range(1 << q):
            k = mask.bit_count()
            count_subset = sum(n for sites, n in partial_law.items() if sites & ~mask == 0)
            assert count_subset == (q - 1) * k ** (q - 1)
            count_onto = sum((-1) ** j * comb(k, j) * (k - j) ** (q - 1)
                             for j in range(k + 1))
            assert partial_law[mask] == (q - 1) * count_onto
            histogram[k] += partial_law[mask]
        assert histogram == HISTOGRAMS[q]


# Counts at 0 through q covered abscissas for a fixed candidate graph.
HISTOGRAMS = {
    2: [0, 2, 2],
    3: [0, 6, 12, 9],
    4: [0, 12, 108, 72, 64],
    5: [0, 20, 560, 1440, 480, 625],
}


def main():
    for q, expected in HISTOGRAMS.items():
        field = range(q)
        tables = field_tables(q)
        if q <= 4:
            profiles = list(product(field, repeat=q))
        else:
            profiles = [tuple(0 for _ in field), tuple(tables[2][x][x] for x in field)]
        for f in profiles:
            check_profile(q, f, tables)
        print(f"F_{q}: {len(profiles)} profiles, all {q**q} intercept functions, "
              f"{q*q} candidate graphs and {2**q} abscissa masks; histogram {expected}")


if __name__ == "__main__":
    main()
