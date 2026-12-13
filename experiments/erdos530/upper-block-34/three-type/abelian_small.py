#!/usr/bin/env python3
"""Labelled coverage histograms for Lemma 1 in abelian groups of orders 12, 27, 48."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from near_tiling import SidonSet, mask, members


GROUPS = {
    2: [(12,), (2, 6)],
    3: [(27,), (3, 9), (3, 3, 3)],
    4: [(48,), (2, 24), (4, 12), (2, 2, 12), (2, 2, 2, 6)],
}


class Group:
    def __init__(self, factors):
        self.points = list(product(*(range(q) for q in factors)))
        index = {p: i for i, p in enumerate(self.points)}
        self.order = len(self.points)

        def combine(p, r, sign):
            return index[tuple((a + sign * b) % q for a, b, q in zip(p, r, factors))]

        self.plus = [[combine(p, r, 1) for r in self.points] for p in self.points]
        self.minus = [[combine(p, r, -1) for r in self.points] for p in self.points]
        exponent = lcm(*factors)
        self.scalings = [
            [index[tuple(u * a % q for a, q in zip(p, factors))] for p in self.points]
            for u in range(1, exponent) if gcd(u, exponent) == 1
        ]


def sidon_catalog(group, k):
    catalog = {}
    for points in combinations(range(group.order), k):
        sums = mask(group.plus[p][q] for p, q in combinations_with_replacement(points, 2))
        if sums.bit_count() == k * (k + 1) // 2:
            gaps = mask(group.minus[p][q] for p in points for q in points if p != q)
            catalog[points] = SidonSet(points, gaps, sums)
    return catalog


def first_sets(group, catalog):
    """One first set per orbit of simultaneous translation and unit scaling."""
    seen = set()
    for a in catalog.values():
        if a.points in seen:
            continue
        orbit = set()
        for scale in group.scalings:
            scaled = [scale[p] for p in a.points]
            for translate in group.plus:
                orbit.add(tuple(sorted(translate[p] for p in scaled)))
        assert orbit.isdisjoint(seen) and all(points in catalog for points in orbit)
        seen.update(orbit)
        yield a, len(orbit)
    assert len(seen) == len(catalog)


def completions(group, k, catalog, a):
    offdiag = mask(group.plus[p][q] for p, q in combinations(a.points, 2))
    gaps = set(members(a.differences))
    sums = set(members(a.sums))
    allowed_at = [
        mask(y for y in range(group.order)
             if group.minus[x][y] not in gaps and group.plus[x][y] not in sums)
        for x in range(group.order)
    ]
    for x in catalog.values():
        if a.differences & x.differences or offdiag & x.sums:
            continue
        allowed = (1 << group.order) - 1
        for p in x.points:
            allowed &= allowed_at[p]
        if allowed.bit_count() < k:
            continue
        used_gaps = a.differences | x.differences
        for y in combinations(members(allowed), k):
            entry = catalog.get(y)
            if entry is not None and (entry.differences & used_gaps) == 0:
                yield x.points, y


def distribution(factors, k):
    group = Group(factors)
    catalog = sidon_catalog(group, k)
    counts = Counter()
    best = None
    witness = None
    orbits = 0
    for a, weight in first_sets(group, catalog):
        orbits += 1
        for x, y in completions(group, k, catalog, a):
            shifts = {group.minus[p][q] for p in x for q in a.points}
            shifts.update(group.minus[q][p] for p in x for q in a.points)
            shifts.update(group.minus[p][q] for p in y for q in a.points)
            coverage = len(shifts)
            counts[coverage] += weight
            if best is None or coverage > best:
                best = coverage
                witness = [[group.points[p] for p in subset] for subset in (a.points, x, y)]

    return dict(factors=factors, k=k, sidon_sets=len(catalog), first_set_orbits=orbits,
                histogram=sorted(counts.items()), triples=sum(counts.values()),
                maximum=best, witness=witness)


if __name__ == "__main__":
    for k, groups in GROUPS.items():
        for factors in groups:
            print(json.dumps(distribution(factors, k), separators=(",", ":")), flush=True)
