#!/usr/bin/env python3
"""Recount with Y fixed up to translation, and check transversals in Z x G."""

from collections import Counter, defaultdict
from itertools import accumulate, combinations, combinations_with_replacement, product
from math import prod
from operator import mul
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from small_spectrum import check_group


def invariant_factors(n, divisor=1):
    """Factor n as d1 ... dr, where 2 <= d1 and each di divides the next."""
    if n == 1:
        yield ()
    for d in range(max(2, divisor), n + 1):
        if d % divisor == 0 and n % d == 0:
            for tail in invariant_factors(n // d, d):
                yield (d,) + tail


class Operations:
    def __init__(self, factors):
        self.n = prod(factors)
        self.strides = tuple(accumulate(factors, mul, initial=1))[:-1]

        def combine(p, q, sign):
            return sum(step * ((p // step + sign * (q // step)) % modulus)
                       for step, modulus in zip(self.strides, factors))

        self.add = [[combine(p, q, 1) for q in range(self.n)] for p in range(self.n)]
        self.sub = [[combine(p, q, -1) for q in range(self.n)] for p in range(self.n)]

    def encode(self, point):
        return sum(x * step for x, step in zip(point, self.strides))


def transversal_ok(group, a, x, y):
    fixed = [(2, p) for p in x] + [(6, q) for q in y]
    for levels in product((0, 4), repeat=len(a)):
        points = fixed + list(zip(levels, a))
        sums = {(i + j, group.add[p][q]) for (i, p), (j, q)
                in combinations_with_replacement(points, 2)}
        if len(sums) != len(points) * (len(points) + 1) // 2:
            return False
    return True


def coverage(group, a, x, y):
    return len({group.sub[p][q] for s, t in ((x, a), (a, x), (y, a))
                for p in s for q in t})


def all_triples_order_12(group):
    subsets = list(combinations(range(group.n), 2))
    return Counter(coverage(group, a, x, y) for a, x, y in product(subsets, repeat=3)
                   if transversal_ok(group, a, x, y))


def recount(group, k):
    """Choose Y, then A, then X, recognizing Sidon sets by directed differences."""
    add, sub = group.add, group.sub
    catalog = {}
    by_gaps = defaultdict(lambda: defaultdict(list))
    for s in combinations(range(group.n), k):
        gaps = frozenset(sub[p][q] for p in s for q in s if p != q)
        if len(gaps) != k * (k - 1):
            continue
        off = frozenset(add[p][q] for p, q in combinations(s, 2))
        sums = off.union(add[p][p] for p in s)
        catalog[s] = (gaps, sums)
        by_gaps[gaps][off, sums].append(s)

    counts = Counter()
    before_iii = 0
    representatives = 0
    for y, (dy, _) in catalog.items():
        if y[0] != 0:
            continue
        centered = (tuple(sorted(sub[p][anchor] for p in y)) for anchor in y)
        if y != min(centered):
            continue
        representatives += 1
        # A possible x avoids both Y + D_A and (A+A) - Y.
        outside_shift = [~sum(1 << add[d][p] for p in y) for d in range(group.n)]
        outside_reflection = [~sum(1 << sub[s][p] for p in y) for s in range(group.n)]
        for da, entries in by_gaps.items():
            if not da.isdisjoint(dy):
                continue
            allowed_by_gaps = (1 << group.n) - 1
            for d in da:
                allowed_by_gaps &= outside_shift[d]
            if allowed_by_gaps.bit_count() < k:
                continue
            for (off, sums), first_sets in entries.items():
                allowed = allowed_by_gaps
                for s in sums:
                    allowed &= outside_reflection[s]
                if allowed.bit_count() < k:
                    continue
                points = (p for p in range(group.n) if allowed & (1 << p))
                for x in combinations(points, k):
                    if x not in catalog:
                        continue
                    dx, xx = catalog[x]
                    if not (dx.isdisjoint(da) and dx.isdisjoint(dy)):
                        continue
                    before_iii += group.n * len(first_sets)
                    if xx.isdisjoint(off):
                        for a in first_sets:
                            assert transversal_ok(group, a, x, y)
                            # The overlap identity in NEAR_TILING.md.
                            doubles = sum(add[p][q] == add[b][b] for b in a for p in x for q in x)
                            covered = 3 * k * k - k * len(set(x).intersection(y)) - doubles
                            assert covered == coverage(group, a, x, y)
                            counts[covered] += group.n
    assert representatives * group.n == len(catalog)
    return counts, len(catalog), before_iii


def cyclic_controls():
    """Read the three accepted cyclic histograms from t-e264bde10d."""
    result = {}
    for line in (HERE / "admissible_kkk.log").read_text().splitlines():
        if line.startswith("N="):
            n = int(line.split()[0][2:])
        elif line.startswith("coverage distribution:") and n in (12, 27, 48):
            pairs = (s.split(":") for s in line.split()[2:])
            result[n] = {int(c): int(count) for c, count in pairs}
    return result


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: check_abelian_small.py [abelian_small.log]")
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else HERE / "abelian_small.log"
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    groups = [(row["k"], tuple(row["factors"])) for row in rows]
    expected = {(k, f) for k in (2, 3, 4) for f in invariant_factors(3 * k * k)}
    assert len(groups) == len(expected) and set(groups) == expected
    controls = cyclic_controls()
    for (k, factors), row in zip(groups, rows):
        group = Operations(factors)
        counts, sidon, before_iii = recount(group, k)
        assert sidon == row["sidon_sets"]
        assert sorted(counts.items()) == [tuple(pair) for pair in row["histogram"]]
        assert sum(counts.values()) == row["triples"] and max(counts, default=None) == row["maximum"]
        if len(factors) == 1:
            assert counts == controls[group.n]
        if k == 2:
            assert counts == all_triples_order_12(group)
        if factors == (3, 3, 3):
            assert before_iii == 0
        if counts:
            witness = [[tuple(p) for p in s] for s in row["witness"]]
            assert all(len(s) == k and len(set(s)) == k for s in witness)
            assert all(len(p) == len(factors) and all(0 <= x < d for x, d in zip(p, factors))
                       for s in witness for p in s)
            # The accepted group predicate checks (i)-(iv) and counts repeated shifts.
            repeats, *_ = check_group(factors, *witness)
            sets = [[group.encode(p) for p in s] for s in witness]
            assert transversal_ok(group, *sets)
            assert group.n - repeats == coverage(group, *sets) == max(counts)
        else:
            assert row["witness"] is None
        print(f"{factors}: {before_iii} before (iii), {sum(counts.values())} labelled triples, "
              f"coverage {sorted(counts.items())}", flush=True)


if __name__ == "__main__":
    main()
