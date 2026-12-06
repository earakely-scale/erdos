"""Exact shift-2 coverage distribution for balanced cyclic three-type systems."""

from collections import Counter
from contextlib import redirect_stdout
from dataclasses import dataclass
from io import StringIO
from itertools import combinations, combinations_with_replacement
from math import gcd
from pathlib import Path
from runpy import run_path


def mask(points):
    result = 0
    for point in points:
        result |= 1 << point
    return result


def members(bits):
    while bits:
        first = bits & -bits
        yield first.bit_length() - 1
        bits ^= first


@dataclass(frozen=True)
class SidonSet:
    points: tuple
    differences: int
    sums: int


def catalog(n, k):
    sets = []
    for points in combinations(range(n), k):
        sums = mask((a + b) % n for a, b in combinations_with_replacement(points, 2))
        if sums.bit_count() != k * (k + 1) // 2:
            continue
        differences = mask((a - b) % n for a in points for b in points if a != b)
        sets.append(SidonSet(points, differences, sums))
    return sets


def incidence(n, sets):
    """Bit i of an entry says that the i-th set contains the point or gap."""
    size = (len(sets) + 7) // 8
    points = [bytearray(size) for _ in range(n)]
    gaps = [bytearray(size) for _ in range(n)]
    for index, entry in enumerate(sets):
        byte, bit = divmod(index, 8)
        flag = 1 << bit
        for point in entry.points:
            points[point][byte] |= flag
        for gap in members(entry.differences):
            gaps[gap][byte] |= flag
    return ([int.from_bytes(row, "little") for row in points],
            [int.from_bytes(row, "little") for row in gaps])


def affine_image(points, u, t, n):
    return tuple(sorted((u * p + t) % n for p in points))


def affine_orbits(n, sets):
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    seen = set()
    for entry in sets:
        if entry.points in seen:
            continue
        orbit = {affine_image(entry.points, u, t, n) for u in units for t in range(n)}
        seen.update(orbit)
        yield entry, len(orbit)
    assert len(seen) == len(sets)


def coverage(n, a, x, y):
    return ({(p - q) % n for p in x for q in a}
            | {(q - p) % n for p in x for q in a}
            | {(p - q) % n for p in y for q in a})


def distribution(k):
    n = 3 * k * k
    sets = catalog(n, k)
    has_point, has_gap = incidence(n, sets)
    every_set = (1 << len(sets)) - 1
    disjoint_gaps = {}
    for differences in {s.differences for s in sets}:
        choices = every_set
        for gap in members(differences):
            # Both difference sets are symmetric. Test one sign of each gap.
            if gap <= n - gap:
                choices &= ~has_gap[gap]
        disjoint_gaps[differences] = choices

    counts = Counter()
    witnesses = {}
    triples = []
    orbit_count = 0
    for a, weight in affine_orbits(n, sets):
        orbit_count += 1
        off_sums = mask((s + t) % n for s, t in combinations(a.points, 2))
        choices_at = []
        for x in range(n):
            # (ii) forbids x-y in D_A. (iv) forbids x+y in A+A.
            choices = disjoint_gaps[a.differences]
            for y in range(n):
                forbidden_gap = a.differences & (1 << ((x - y) % n))
                forbidden_sum = a.sums & (1 << ((x + y) % n))
                if forbidden_gap or forbidden_sum:
                    choices &= ~has_point[y]
            choices_at.append(choices)

        for x in sets:
            if a.differences & x.differences or off_sums & x.sums:
                continue
            # All remaining Y are Sidon and satisfy (i), (ii), (iv).
            choices = disjoint_gaps[x.differences]
            for point in x.points:
                choices &= choices_at[point]
            if not choices:
                continue

            meets_x = 0
            for point in x.points:
                meets_x |= has_point[point]
            # |(X-A) intersect (A-X)| counts the ordered solutions x+x'=2a.
            overlap = sum((x1 + x2 - 2 * p) % n == 0
                          for p in a.points for x1 in x.points for x2 in x.points)
            for common, ys in ((0, choices & ~meets_x), (1, choices & meets_x)):
                if not ys:
                    continue
                covered = n - overlap - k * common
                counts[covered] += weight * ys.bit_count()
                if covered not in witnesses:
                    y = sets[(ys & -ys).bit_length() - 1]
                    witness = a.points, x.points, y.points
                    assert len(coverage(n, *witness)) == covered
                    witnesses[covered] = witness
                if k == 4:
                    triples.extend((a.points, x.points, sets[i].points) for i in members(ys))
    return len(sets), orbit_count, counts, witnesses, triples


def triple_orbits(n, triples):
    """Classify the small final list, including stabilizers of the first set."""
    seen = set()
    for triple in sorted(triples):
        if triple in seen:
            continue
        images = {tuple(affine_image(s, u, t, n) for s in triple)
                  for u in range(1, n) if gcd(u, n) == 1 for t in range(n)}
        seen.update(images)
        yield triple, len(images)


def main():
    # The accepted file prints its own regression checks when loaded.
    with redirect_stdout(StringIO()):
        inherited = run_path(str(Path(__file__).with_name("check_examples.py")))
    _, *old = next(row for row in inherited["EX"] if row[0] == 48)
    assert inherited["cyclic_conditions"](48, *old)
    assert inherited["admissible"](48, *old)
    assert len(coverage(48, *old)) == 37
    for k in (2, 3, 4):
        n = 3 * k * k
        sets, orbits, counts, witnesses, triples = distribution(k)
        for covered, witness in witnesses.items():
            assert inherited["cyclic_conditions"](n, *witness)
            assert inherited["admissible"](n, *witness)
            assert len(coverage(n, *witness)) == covered
        best = max(counts)
        print(f"k={k} N={n} Sidon sets={sets} affine orbits of A={orbits}")
        print("coverage and labelled triple counts:", sorted(counts.items()))
        print(f"total triples={counts.total()} maximum={best} witness={witnesses[best]}")
        if triples:
            orbit_counts = Counter()
            for (a, x, y), size in triple_orbits(n, triples):
                assert inherited["cyclic_conditions"](n, a, x, y)
                assert inherited["admissible"](n, a, x, y)
                assert len(set(x) & set(y)) == 1
                covered = len(coverage(n, a, x, y))
                orbit_counts[covered] += size
                print(f"orbit size {size}, cover {covered}: {a} {x} {y}")
            assert orbit_counts == counts


if __name__ == "__main__":
    main()
