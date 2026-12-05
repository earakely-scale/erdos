"""Enumerate affine parabola intersections and common shifts over small prime fields."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_local_patterns import subsets, translate
from check_parabola_patterns import parabola_images


def graph(p, slope, intercept):
    return frozenset((x, (x*x + slope*x + intercept) % p) for x in range(p))


def linear_image(p, matrix, points):
    u, v, w, r = matrix
    return frozenset(((u*x + v*y) % p, (w*x + r*y) % p) for x, y in points)


def check_geometry(p, plane, matrices, graphs):
    standard = set(graphs.values())
    base = graphs[0, 0]
    assert {translate(base, z, p) for z in plane} == standard
    assert len(standard) == p*p
    curves = set()
    preserving = set()
    for matrix in matrices:
        u, v, w, r = matrix
        moved = linear_image(p, matrix, base)
        aligned = moved in standard
        assert aligned == (v == 0 and r == u*u % p)
        if aligned:
            preserving.add(matrix)
        translates = set()
        for h, k in plane:
            curve = translate(moved, (h, k), p)
            assert (curve in standard) == aligned
            if aligned:
                m = (w * pow(u, -1, p) - 2*h) % p
                c = (k - h*h - m*h) % p
                assert curve == graphs[m, c]
            translates.add(curve)
        assert len(translates) == p*p
        curves.update(translates)

    assert len(matrices) == (p*p - 1) * (p*p - p)
    assert len(preserving) == p * (p - 1)
    assert len(curves) == p*p * (p*p - 1)
    assert all(len(curve & candidate) <= 4 for curve in curves - standard
               for candidate in standard)
    print(f"Over F_{p}, {len(preserving)} of {len(matrices)} matrices preserve the translation "
          f"class, {len(curves)} distinct affine parabolas")
    return curves, preserving


def check_single_changes(p, hits, bound):
    """For a conditional table, compare only pairs of admissible functions."""
    for b, before in hits.items():
        for m, old in enumerate(b):
            for new in range(old + 1, p):
                other = b[:m] + (new,) + b[m+1:]
                if other in hits:
                    assert abs(before - hits[other]) <= bound


def check_sections(p, graphs, curves, images):
    labels = {curve: label for label, curve in graphs.items()}
    sideways = frozenset((t*t % p, t) for t in range(p))
    assert sideways not in labels
    beta = 1 - Fraction(p - 1, p)**(p - 1)
    alpha = 1 - Fraction(p - 1, p)**p
    assert len(images) == p**p
    for curve in curves:
        hits = {b: len(image & curve) for b, image in images.items()}
        assert Fraction(sum(hits.values()), p * len(hits)) == alpha
        if curve in labels:
            m, c = labels[curve]
            assert all(h == p for b, h in hits.items() if b[m] == c)
            hits = {b: h for b, h in hits.items() if b[m] != c}
            assert len(hits) == (p - 1) * p**(p - 1)
            assert Fraction(sum(hits.values()), p * len(hits)) == beta

        if p == 3 or curve in (graphs[0, 0], sideways):
            check_single_changes(p, hits, 1 if curve in labels else 4)
        if curve == sideways:
            histogram = Counter(hits.values())
            counts = tuple(histogram[k] for k in range(p + 1))
            if p == 5:
                assert counts == (4, 76, 476, 1154, 1060, 355)
            print(f"Over F_{p}, the hit histogram on (t²,t) is {counts}")

    for b, image in images.items():
        if b[0] != 0:
            crossings = {-b[n] * pow(n, -1, p) % p for n in range(1, p)}
            assert crossings == {x for x, _ in graphs[0, 0] & image}
    print(f"Over F_{p}, the unselected standard mean is {beta} and the unconditional "
          f"mean is {alpha} across all {len(images)} functions and {len(curves)} curves")


def translated_lists(p, plane, templates):
    return [[translate(template, z, p) for template in templates] for z in plane]


def matching_offsets(rows, selected):
    """Count common shifts by the set of offsets equal to a selected curve."""
    return Counter(frozenset(d for d, curve in enumerate(row) if curve in selected)
                   for row in rows)


def check_orientations(p, plane, matrices, preserving, graphs, b):
    templates = [graphs[0, d] for d in range(p)]
    prescribed_rows = translated_lists(p, plane, templates)
    selected = [graphs[m, c] for m, c in enumerate(b)]
    uniform_offsets = {frozenset({d}): p for d in range(p)}
    prescribed = Counter()
    transformed = Counter()
    for matrix in matrices:
        moved_selected = {linear_image(p, matrix, curve) for curve in selected}
        moved_templates = [linear_image(p, matrix, curve) for curve in templates]
        fixed = matching_offsets(prescribed_rows, moved_selected)
        adaptive = matching_offsets(translated_lists(p, plane, moved_templates), moved_selected)
        assert fixed == (uniform_offsets if matrix in preserving else {frozenset(): p*p})
        assert adaptive == uniform_offsets
        prescribed.update(fixed)
        transformed.update(adaptive)

    total = len(matrices) * len(plane)
    for offsets in subsets(range(p)):
        fixed = sum(count for choices, count in prescribed.items() if offsets & choices)
        adaptive = sum(count for choices, count in transformed.items() if offsets & choices)
        assert Fraction(fixed, total) == Fraction(len(offsets), p * (p*p - 1))
        assert Fraction(adaptive, total) == Fraction(len(offsets), p)
        if p == 5 and offsets == {0, 2}:
            assert (fixed, adaptive, total) == (200, 4800, 12000)
            print(f"Over F_5 with b(m)=m² and offsets {{0,2}}, {fixed} prescribed and "
                  f"{adaptive} transformed matches among {total} matrix/shift pairs")


def main():
    for p in (3, 5):
        plane = tuple(product(range(p), repeat=2))
        matrices = [(u, v, w, r) for u, v, w, r in product(range(p), repeat=4)
                    if (u*r - v*w) % p]
        graphs = {(m, c): graph(p, m, c) for m, c in plane}
        curves, preserving = check_geometry(p, plane, matrices, graphs)
        images = parabola_images(p)
        check_sections(p, graphs, curves, images)
        functions = images.keys() if p == 3 else [tuple(m*m % p for m in range(p))]
        for b in functions:
            check_orientations(p, plane, matrices, preserving, graphs, b)
        print(f"Checked all {2**p} offset lists over F_{p}")

    p = 7
    standard = graph(p, 0, 0)
    parameters = [t for t in range(p) if (t*t % p, t) in standard]
    assert parameters == [0, 1, 2, 4]
    print(f"Over F_7, (t²,t) meets y=x² at parameters {parameters}")


if __name__ == "__main__":
    main()
