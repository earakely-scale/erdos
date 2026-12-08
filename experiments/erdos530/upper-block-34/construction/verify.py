"""Verify all finite systems, the three collision groupings, and the digit-lift bounds."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "four-column"))
from enumerate_systems import families, sidon
from ruzsa import WEIGHTS, TYPES
from search import forbidden


def difference_conflicts(width, domains):
    """Generate both orientations of the parallelogram, independent of the SAT sum clauses."""
    sites = {column + block * width: 1 + p * width + column
             for p, domain in enumerate(domains) for column in domain for block in TYPES[p]}
    gaps = defaultdict(list)
    for a, b in combinations(sorted(sites), 2):
        gaps[b - a].append((a, b))
    separated, interlaced = set(), set()
    for records in gaps.values():
        for (a, b), (c, d) in combinations(records, 2):
            physical = {a, b, c, d}
            fibres = {sites[x] for x in physical}
            if len(fibres) != len(physical):
                continue
            clause = tuple(sorted(-f for f in fibres))
            if b <= c:
                separated.add(clause)
            if c <= b:
                interlaced.add(clause)
    return separated, interlaced


def check_lifts(width, counts, mean):
    """Exact inequalities of the digit-lift proposition for *all* multipliers h >= 2."""
    w = max(WEIGHTS)
    for h in (2, 3):
        assert (mean + w * (h - 1))**2 < Fraction(9, 4) * width * h
    n = sum(counts)
    a = Fraction(n, 4)
    b = 2 * n + max(0, Fraction(n * n, 4) - 2 * n) / Fraction(4)
    # w (a + sqrt(b)) < 3 sqrt(width)/2, squared twice with positive sides.
    gap = Fraction(9 * width, 4) / w**2 - a**2 - b
    assert gap > 0 and gap**2 > 4 * a**2 * b


def main():
    digit_cap_sq = Fraction(2144141, 1562500)
    for width, expected in [(1, digit_cap_sq), (2, Fraction(2224281, 2000000))]:
        best = max(sum(WEIGHTS[p]**2 for _, p in family) / Fraction(width)
                   for family in families(TYPES, width, 6 * width))
        assert best == expected
        print(f"Base width {width}: maximum squared-weight sum / width = {best}")
    assert max(WEIGHTS)**2 * Fraction(5, 2) < digit_cap_sq
    assert sum(w**2 for w in WEIGHTS) / 2 < digit_cap_sq < Fraction(9, 4)
    for width in range(1, 6):
        domains = [range(width)] * len(TYPES)
        short, crossed = difference_conflicts(width, domains)
        assert short == crossed == forbidden(width, domains)
        print(f"L={width}: all three encodings give {len(short)} forbidden fibre supports")
    print("L counts mean transversals cyclic-gaps/(L-1) squared-margin/L")
    rows = json.loads((HERE / "witnesses.json").read_text())
    assert [row["width"] for row in rows] == [6, 13, 19, 24, 25, 29, 30]
    for row in rows:
        width, domains = row["width"], row["columns"]
        assert len(domains) == len(TYPES)
        assert all(xs == sorted(set(xs)) and all(0 <= x < width for x in xs) for xs in domains)
        counts = [len(xs) for xs in domains]
        mean = sum(w * n for w, n in zip(WEIGHTS, counts))
        margin = mean**2 / width - Fraction(9, 4)
        assert margin > 0
        options = [tuple(x + b * width for b in TYPES[p])
                   for p, xs in enumerate(domains) for x in xs]
        transversals = 0
        for points in product(*options):
            assert sidon(points)
            transversals += 1
        short, crossed = difference_conflicts(width, domains)
        assert not short and not crossed and not forbidden(width, domains)
        gaps = [(x - y) % width for xs in domains for x, y in permutations(xs, 2)]
        assert len(gaps) == len(set(gaps)) and 0 not in gaps
        if width in (13, 19, 25, 29):
            assert len(gaps) == width - 1
        check_lifts(width, counts, mean)
        print(width, counts, mean, transversals, f"{len(gaps)}/{width-1}", margin)


if __name__ == "__main__":
    main()
