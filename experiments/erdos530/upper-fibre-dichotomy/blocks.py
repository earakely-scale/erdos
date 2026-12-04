"""Exact certificates for difference counts between aligned blocks."""

import csv
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path


def partitions(blocks):
    """All set partitions, with parts ordered by their least block."""
    if not blocks:
        yield ()
        return
    first, *rest = blocks
    for count in range(len(rest) + 1):
        for others in combinations(rest, count):
            part = (first, *others)
            remaining = tuple(x for x in rest if x not in part)
            for tail in partitions(remaining):
                yield (part, *tail)


def weights(pattern, deletion):
    return [1 - prod(deletion[i] for i in part) for part in pattern]


def gap_matrix(pattern, gap):
    differences = [[{a - b for a in p for b in q} for q in pattern] for p in pattern]
    return [[Q(int(gap in e) + int(-gap in e), 2) for e in row] for row in differences]


def mixture(matrices, coefficients):
    return [[sum(weight * matrices[s][i][j] for s, weight in coefficients)
             for j in range(len(matrices[0]))] for i in range(len(matrices[0]))]


def positive_definite(matrix):
    """Successive positive pivots and symmetric Schur complements over Q."""
    while matrix:
        pivot = matrix[0][0]
        if pivot <= 0:
            return False
        matrix = [[row[j] - row[0] * matrix[0][j] / pivot
                   for j in range(1, len(matrix))] for row in matrix[1:]]
    return True


def multiply(matrix, vector):
    return [sum(a * b for a, b in zip(row, vector)) for row in matrix]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def directions():
    path = Path(__file__).with_name("block-profiles.csv")
    result = {}
    with path.open(newline="") as f:
        for row in csv.DictReader(f):
            pattern = tuple(tuple(map(int, part)) for part in row["partition"].split("|"))
            vector = tuple(map(int, row["direction"].split()))
            assert pattern not in result and len(pattern) == len(vector) and min(vector) >= 0
            result[pattern] = vector
    return result


def classify(deletion):
    # Each row sums to one. Row zero is the same-column estimate.
    certificates = (
        ((0, Q(3, 4)), (1, Q(1, 4))),
        ((0, Q(3, 4)), (2, Q(1, 4))),
        ((0, Q(4, 5)), (2, Q(1, 5))),
        ((0, Q(17, 20)), (1, Q(3, 20))),
        ((0, Q(69, 100)), (1, Q(17, 100)), (2, Q(14, 100))),
    )
    assert all(sum(v for _, v in row) == 1 and min(v for _, v in row) >= 0
               for row in certificates)
    unresolved = directions()
    counts = Counter()
    for p in partitions(tuple(range(8))):
        w = weights(p, deletion)
        if dot(w, w) < Q(9, 4):
            counts["same column"] += 1
            continue
        matrix = [gap_matrix(p, s) for s in range(3)]
        for row in certificates:
            q = mixture(matrix, row)
            slack = [[9 * q[i][j] - 4 * w[i] * w[j] for j in range(len(p))]
                     for i in range(len(p))]
            if positive_definite(slack):
                counts["combined gaps"] += 1
                break
        else:
            v = unresolved.pop(p)
            capacity = max(dot(v, multiply(gap_matrix(p, s), v)) for s in range(8))
            assert 4 * dot(w, v)**2 > 9 * capacity
            counts["direction above threshold"] += 1
    assert not unresolved
    assert counts == {"same column": 3361, "combined gaps": 745, "direction above threshold": 34}
    print("All 4140 block partitions:", dict(counts))

    pairing = ((0, 1), (3, 4), (5, 7), (2,), (6,))
    w = weights(pairing, deletion)
    q = mixture([gap_matrix(pairing, s) for s in range(2)], ((0, Q(3, 5)), (1, Q(2, 5))))
    dual = [Q(x, 283000) for x in (137396, 116589, 121581, 245505, 258546)]
    assert positive_definite(q) and multiply(q, dual) == w
    squared = dot(w, dual) / 8
    assert squared == Q(3063079961, 11320000000) < Q(52019, 100000)**2
    assert dot(w, w) / 8 == Q(29891629, 100000000) > Q(9, 32)
    print("Mixed-shift pairing, certified squared coefficient:", squared)

    example = ((0, 3), (1, 4), (2, 5), (6,), (7,))
    v = (1,) * 5
    capacities = [dot(v, multiply(gap_matrix(example, s), v)) for s in range(8)]
    assert capacities == [5, 5, 5, 5, 4, 3, 2, 1]
    relaxed = sum(weights(example, deletion))**2 / (8 * max(capacities))
    assert relaxed == Q(1150634241, 4000000000) > Q(9, 32)
    print("One relaxed profile, squared coefficient:", relaxed)


def is_sidon(points):
    sums = [a + b for a, b in combinations_with_replacement(points, 2)]
    return len(set(sums)) == len(sums)


def check_small_systems():
    """Enumerate every transversal independently before testing the window counts."""
    length = 3
    pattern = ((0, 1), (3, 4), (5, 7), (2,), (6,))
    options = [(x, p) for p in pattern for x in range(length)]
    valid = rejected = collisions = 0
    for fibres in combinations(options, 4):
        physical = [tuple(x + b * length for b in p) for x, p in fibres]
        if any(not is_sidon(section) for section in product(*physical)):
            rejected += 1
            continue
        valid += 1
        for s in range(8):
            records = {}
            diagonals = 0
            for i, (x, p) in enumerate(fibres):
                for j, (y, q) in enumerate(fibres):
                    if not any(a - b == s for a in p for b in q):
                        continue
                    if i == j:
                        diagonals += 1
                    else:
                        records.setdefault(x - y, []).append((i, j))
            for pairs in records.values():
                for (f, g), (h, k) in combinations(pairs, 2):
                    assert {f, g} & {h, k}
                    collisions += 1
            u = 3
            from_differences = u * diagonals + sum(
                len(pairs) * max(0, u - abs(d)) for d, pairs in records.items())
            from_windows = 0
            for z in range(1 - u, length):
                parts = [p for x, p in fibres if z <= x < z + u]
                from_windows += sum(any(a - b == s for a in p for b in q)
                                    for p in parts for q in parts)
            assert from_windows == from_differences <= u**2 + 175 * len(fibres) * u
    assert valid and rejected and collisions
    print("Four-fibre systems in three columns:", valid, "valid,", rejected,
          "rejected;", collisions, "shared-fibre comparisons")
