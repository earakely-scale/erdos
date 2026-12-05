"""Exact checks for void probabilities, prescribed patterns and Gowers cubes."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb


def add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def translate(points, z, p):
    return frozenset(add(x, z, p) for x in points)


def subsets(points):
    for size in range(len(points) + 1):
        for subset in combinations(points, size):
            yield frozenset(subset)


def linear_tables(source, plane, p):
    """The ordered source images for every choice of the two matrix columns."""
    for (a, c), (b, d) in product(plane, repeat=2):
        yield tuple(((a*x + b*y) % p, (c*x + d*y) % p) for x, y in source)


def affine_counts(images, plane, p):
    """Keep the multiplicity of each linear image when averaging translations."""
    translates = Counter()
    for image, maps in images.items():
        for z in plane:
            translates[translate(image, z, p)] += maps

    @cache
    def void(mask):
        return sum(count for image, count in translates.items() if image.isdisjoint(mask))

    assert void(frozenset()) == p**6
    return translates, void


def check_hits(source, tables, plane, p, void):
    """Count source hits with multiplicity and check every Bonferroni order."""
    line = frozenset(((0, 0), (1, 0), (2, 0)))
    triple = frozenset(((0, 0), (1, 0), (0, 1)))
    square = triple | {(1, 1)}
    line_plus_point = line | {(0, 1)}
    q = len(plane)
    for mask in (frozenset(), square, line_plus_point, frozenset(plane)):
        hits = Counter()
        contained = Counter()
        for row in tables:
            for z in plane:
                preimage = {x for x, y in zip(source, row) if add(y, z, p) in mask}
                hits[len(preimage)] += 1
                for shape in (line, triple, square):
                    contained[shape] += shape <= preimage
        denominator = sum(hits.values())
        assert denominator == p**6 and hits[0] == void(mask)
        truncation = 0
        for order in range(len(source) + 2):
            moment = sum(weight * comb(h, order) for h, weight in hits.items())
            truncation += (-1)**order * moment
            assert (-1)**order * (truncation - hits[0]) >= 0
            if order >= len(source):
                assert truncation == hits[0]

        # Three independent labels determine the fourth parallelogram vertex.
        sums = Counter(add(x, y, p) for x, y in product(mask, repeat=2))
        energy = sum(count**2 for count in sums.values())
        probabilities = tuple(Fraction(contained[t], denominator) for t in (line, triple, square))
        assert probabilities[1] == Fraction(len(mask), q)**3
        assert probabilities[2] == Fraction(energy, q**3)
        if mask == square:
            assert probabilities == (Fraction(4, 81), Fraction(64, 729), Fraction(36, 729))
        if mask == line_plus_point:
            assert probabilities == (Fraction(10, 81), Fraction(64, 729), Fraction(40, 729))
        if len(mask) == 4:
            values = ", ".join(map(str, probabilities))
            print(f"Target {sorted(mask)} gives {values} for the line, triple and parallelogram")


def pattern_count(void, empty, occupied):
    if not empty.isdisjoint(occupied):
        return 0
    return sum((-1)**len(extra) * void(empty | extra) for extra in subsets(occupied))


def check_patterns(plane, translates, void):
    cells = frozenset(plane)
    checked = 0
    for empty in subsets(cells):
        for occupied in subsets(cells - empty):
            direct = sum(count for image, count in translates.items()
                         if empty.isdisjoint(image) and occupied <= image)
            assert direct == pattern_count(void, empty, occupied)
            checked += 1
    assert checked == 3**len(plane)
    print(f"Checked all {checked} empty/occupied/unspecified labellings of the ternary plane")


def check_shift_pairs(plane, tables, p, void):
    empty = frozenset({(0, 0)})
    occupied = frozenset({(1, 0), (0, 1)})
    support = empty | occupied
    histogram = Counter()
    pairs = Counter()
    for row in tables:
        image = frozenset(row)
        successes = set()
        for z in plane:
            shifted = translate(image, z, p)
            if empty.isdisjoint(shifted) and occupied <= shifted:
                successes.add(z)
        histogram[len(successes)] += 1
        for z, w in product(plane, repeat=2):
            if z in successes and w in successes:
                delta = ((z[0] - w[0]) % p, (z[1] - w[1]) % p)
                pairs[delta] += 1

    overlaps = 0
    for delta in plane:
        overlaps += not support.isdisjoint(translate(support, delta, p))
        combined_empty = empty | translate(empty, delta, p)
        combined_occupied = occupied | translate(occupied, delta, p)
        assert pairs[delta] == pattern_count(void, combined_empty, combined_occupied)
    q = len(plane)
    assert overlaps == 7 and histogram == {0: 25, 1: 18, 2: 30, 3: 8}
    mean = Fraction(sum(k * count for k, count in histogram.items()), len(tables) * q)
    second = Fraction(sum(k*k * count for k, count in histogram.items()), len(tables) * q**2)
    assert mean == Fraction(34, 243) and second == Fraction(70, 2187)
    assert second == Fraction(sum(pairs.values()), len(tables) * q**2)
    assert second - mean**2 == Fraction(734, 59049)
    print(f"Successful shifts per map {dict(sorted(histogram.items()))}, "
          f"mean {mean}, same-map second moment {second}")
    print(f"{overlaps} overlapping relative shifts, pair counts in plane order "
          f"{[pairs[delta] for delta in plane]}")


def cube_vertices(directions, p):
    vertices = [(0, 0)]
    for h in directions:
        vertices += [add(t, h, p) for t in vertices]
    return vertices


def check_cube_expansion(s, directions, plane, images, void, p):
    """Compare every coefficient in the vacancy center, including repeated vertices."""
    v = 2**s
    index_sets_by_size = [tuple(combinations(range(v), k)) for k in range(v + 1)]
    direction_counts = Counter()
    missing = {True: Counter(), False: Counter()}
    from_void = {True: [0] * (v + 1), False: [0] * (v + 1)}
    for hs in directions:
        vertices = cube_vertices(hs, p)
        distinct = len(set(vertices)) == v
        direction_counts[distinct] += 1
        for x in plane:
            locations = [add(x, t, p) for t in vertices]
            for image, weight in images.items():
                missing[distinct][sum(y not in image for y in locations)] += weight
        for k, index_sets in enumerate(index_sets_by_size):
            for indices in index_sets:
                mask = frozenset(vertices[i] for i in indices)
                from_void[distinct][k] += void(mask)

    # A cube with t missing occurrences contributes u^(v-t) (u-1)^t.
    # Its coefficient of u^(v-k), up to sign, is choose(t,k).
    signed = 0
    for distinct, histogram in missing.items():
        for k in range(v + 1):
            direct = sum(count * comb(t, k) for t, count in histogram.items())
            assert direct == from_void[distinct][k]
        signed += sum((-1)**t * count for t, count in histogram.items())
    total = sum(direction_counts.values()) * len(plane) * sum(images.values())
    return direction_counts, Fraction(signed, 2**v * total)  # vacancy center u = 1/2


def main():
    p = 3
    plane = tuple(product(range(p), repeat=2))
    source = [x for x in plane if sum(x) <= 2]
    tables = list(linear_tables(source, plane, p))
    images = Counter(map(frozenset, tables))
    rank_and_size = Counter()
    first, second = source.index((1, 0)), source.index((0, 1))
    for row in tables:
        (a, c), (b, d) = row[first], row[second]
        rank = 2 if (a*d - b*c) % p else int(any((a, b, c, d)))
        rank_and_size[rank, len(set(row))] += 1
    assert rank_and_size == {(0, 1): 1, (1, 3): 32, (2, 6): 48}
    translates, void = affine_counts(images, plane, p)
    check_hits(source, tables, plane, p, void)
    check_patterns(plane, translates, void)
    check_shift_pairs(plane, tables, p, void)
    for s, repeats, expected in ((2, 33, Fraction(14825, 944784)),
                                 (3, 729, Fraction(208753, 136048896))):
        counts, moment = check_cube_expansion(s, product(plane, repeat=s), plane, images, void, p)
        assert counts[False] == repeats and sum(counts.values()) == len(plane)**s
        assert counts[False] * len(plane) <= comb(2**s, 2) * len(plane)**s
        assert moment == expected
        print(f"F_3 order {s} has {counts[True]} distinct and {counts[False]} repeated "
              f"direction tuples. Mean normalized cube product at 1/2 is {moment}")

    # A ternary plane has no eight-distinct-vertex cube. Check one over F_5.
    p = 5
    plane = tuple(product(range(p), repeat=2))
    images = Counter(map(frozenset, linear_tables(source, plane, p)))
    _, void = affine_counts(images, plane, p)
    hs = ((1, 0), (2, 0), (0, 1))
    counts, moment = check_cube_expansion(3, [hs], plane, images, void, p)
    assert counts == {True: 1} and moment == Fraction(2073, 4000000)
    print(f"F_5, eight distinct vertices, 625 matrices and 25 shifts give "
          f"fixed-direction cube product {moment} at 1/2")


if __name__ == "__main__":
    main()
