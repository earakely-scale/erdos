"""Exact local patterns, line sections, cubes and full translates for parabola unions."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from pathlib import Path

# Isolated Python omits the script directory. Use the accepted local-pattern checker.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_local_patterns import check_cube_expansion, check_patterns, subsets, translate


def parabola_images(p):
    return {
        intercepts: frozenset((x, (x*x + m*x + c) % p)
                              for m, c in enumerate(intercepts) for x in range(p))
        for intercepts in product(range(p), repeat=p)
    }


def check_voids(p, plane, images, shifted_images):
    """Compare avoidance and collision counts on every mask, including the empty mask."""
    shifted_voids = {}
    for mask in subsets(plane):
        k = len(mask)
        allowed = []
        loss = collisions = 0
        for m in range(p):
            fibres = Counter((y - x*x - m*x) % p for x, y in mask)
            allowed.append(p - len(fibres))
            loss += k - len(fibres)
            collisions += sum(comb(size, 2) for size in fibres.values())
        cross_column_pairs = sum(u[0] != v[0] for u, v in combinations(mask, 2))
        assert loss <= collisions == cross_column_pairs <= comb(k, 2)

        missed = sum(mask.isdisjoint(image) for image in images.values())
        shifted = sum(weight for image, weight in shifted_images.items() if mask.isdisjoint(image))
        assert missed == prod(allowed)
        assert shifted == len(plane) * missed
        shifted_voids[mask] = shifted
    assert len(shifted_voids) == 2**len(plane)
    print(f"Checked forbidden-intercept collisions and void counts on all {len(shifted_voids)} masks")
    return shifted_voids


def check_mixed_fixture(p, plane, images):
    empty = {(0, 0)}
    occupied = {(1, 0), (0, 1)}
    masks = [(translate(empty, z, p), translate(occupied, z, p)) for z in plane]
    histogram = Counter(sum(e.isdisjoint(image) and o <= image for e, o in masks)
                        for image in images.values())
    mean = Fraction(sum(count * weight for count, weight in histogram.items()),
                    len(images) * len(plane))
    assert histogram == {0: 3, 1: 9, 2: 9, 3: 6} and mean == Fraction(5, 27)
    print(f"Mixed pattern, counts of successful shifts {dict(sorted(histogram.items()))}, mean {mean}")


def check_lines(p, images):
    vertical = [frozenset((c, y) for y in range(p)) for c in range(p)]
    nonvertical = [frozenset((x, (m*x + c) % p) for x in range(p))
                   for m, c in product(range(p), repeat=2)]
    all_lines = vertical + nonvertical
    assert len(set(all_lines)) == p * (p + 1)
    hits = {b: [len(image & line) for line in all_lines] for b, image in images.items()}
    expected_density = 1 - Fraction(p - 1, p)**p
    for i in range(len(all_lines)):
        histogram = Counter(row[i] for row in hits.values())
        expected = {1: 3, 2: 18, 3: 6} if i < p else {0: 1, 1: 3, 2: 15, 3: 8}
        assert histogram == expected
        assert Fraction(sum(k * n for k, n in histogram.items()), p * len(images)) == expected_density

    changes = 0
    for b, image in images.items():
        for m, old in enumerate(b):
            for new in range(old + 1, p):
                other = b[:m] + (new,) + b[m+1:]
                assert len(image ^ images[other]) <= 2*p
                for i, (before, after) in enumerate(zip(hits[b], hits[other])):
                    assert abs(before - after) <= (1 if i < p else 2)
                changes += 1
    assert changes == len(images) * p * (p-1) // 2
    print(f"All {len(all_lines)} lines have mean density {expected_density}. "
          f"Checked the line bounds on {changes} single-intercept changes")


def check_full_templates(p, plane, images):
    templates = [frozenset((x, (x*x + d) % p) for x in range(p)) for d in range(p)]
    translated = [[translate(template, z, p) for template in templates] for z in plane]
    lists = list(subsets(range(p)))
    for b, image in images.items():
        full_at_shift = []
        for (a, h), row in zip(plane, translated):
            full = {d for d, template in enumerate(row) if template <= image}
            assert full == {(b[-2*a % p] - a*a - h) % p}
            full_at_shift.append(full)
        for offsets in lists:
            count = sum(bool(offsets & full) for full in full_at_shift)
            assert count == p * len(offsets)
    zero_image = images[(0,) * p]
    for d in range(p):
        intersections = Counter(len(row[d] & zero_image) for row in translated)
        assert intersections == {p-1: p*p - p, p: p}
    print(f"Checked the unique full template at all {len(plane)} shared shifts for "
          f"each of {len(images)} functions and all {len(lists)} offset sets")


def main():
    p = 3
    plane = tuple(product(range(p), repeat=2))
    images = parabola_images(p)
    assert len(images) == 27
    shifted_images = Counter(translate(image, z, p) for image in images.values() for z in plane)
    voids = check_voids(p, plane, images, shifted_images)
    check_patterns(plane, shifted_images, voids.__getitem__)
    check_mixed_fixture(p, plane, images)
    check_lines(p, images)
    check_full_templates(p, plane, images)

    weights = Counter(images.values())
    for s, repeated, expected in ((2, 33, Fraction(539, 34992)),
                                  (3, 729, Fraction(7363, 5038848))):
        counts, moment = check_cube_expansion(s, product(plane, repeat=s), plane,
                                              weights, voids.__getitem__, p)
        assert counts[False] == repeated and sum(counts.values()) == len(plane)**s
        assert moment == expected
        print(f"Order {s} has {counts[True]} distinct-vertex and {repeated} repeated-vertex "
              f"direction tuples. Mean normalized cube product at center 1/2 is {moment}")


if __name__ == "__main__":
    main()
