#!/usr/bin/env python3
"""Check small Petersen strata by enumerating all matching-weight orders and deduplicating tables."""
import argparse
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("run without -O so that the enumeration checks execute")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from petersen import EDGES, N, PAIRS, SINGLES, cert, check_boxes, check_table, largest_matchings
from petersen_enum import orientations
from search.near1 import lp_feasible


def extensions(stars):
    before = [set() for _ in EDGES]
    for v, star in enumerate(stars):
        ranks = [EDGES.index(tuple(sorted((v, w)))) for w in star]
        for i, e in enumerate(ranks):
            before[e].update(ranks[:i])

    def visit(order, used):
        if len(order) == N:
            yield order
        for e in range(N):
            if e not in used and before[e] <= used:
                yield from visit(order + (e,), used | {e})

    yield from visit((), set())


def complete_orders(order):
    """Compare all 105 pairs of matchings on the cone of positive successive singleton gaps."""
    mixed = []
    for a, b in combinations(PAIRS, 2):
        row = []
        prefix = 0
        for e in order[:-1]:
            prefix += ((a >> e) & 1) - ((b >> e) & 1)
            row.append(prefix)
        assert any(row)
        if min(row) < 0 < max(row):
            mixed.append(row)
    rows = [tuple(int(i == j) for i in range(N - 1)) for j in range(N - 1)]

    def visit(k, gaps):
        if k == len(mixed):
            weights = [1] * N
            for j in reversed(range(N - 1)):
                weights[order[j]] = weights[order[j + 1]] + gaps[j]
            yield weights
            return
        for sign in (1, -1):
            row = tuple(sign * z for z in mixed[k])
            rows.append(row)
            point = gaps
            if sum(a * b for a, b in zip(row, gaps)) <= 0:
                point = lp_feasible(rows, N - 1)
            if point is not None:
                yield from visit(k + 1, point)
            rows.pop()

    yield from visit(0, [Fraction(1)] * (N - 1))


def main():
    expected = {4263: 4, 1284: 18, 711: 45}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--orders", type=int, nargs="+", choices=sorted(expected), default=list(expected))
    args = parser.parse_args()
    stars = orientations()
    options = largest_matchings()
    groups = cert.split_patterns(N)
    for i in args.orders:
        tables = {}
        linear = matching_orders = 0
        for order in extensions(stars[i]):
            linear += 1
            for weights in complete_orders(order):
                matching_orders += 1
                score = {m: sum(weights[j] for j in range(N) if m >> j & 1)
                         for m in (0,) + SINGLES + PAIRS}
                assert len({score[s] for s in PAIRS}) == len(PAIRS)
                table = tuple(max(c, key=score.__getitem__) for c in options)
                tables.setdefault(table, weights)
        assert len(tables) == expected[i]
        leaves = depth = 0
        for table, weights in tables.items():
            check_table(options, table, weights, False)
            values = cert.root_values(groups, table)
            ok, stats, grid = check_boxes(table, weights, values, Fraction(2))
            assert ok and grid == "midpoints"
            leaves += stats.counts()[2] + 1
            depth = max(depth, stats.depth)
        print(f"star_class={i} singleton_extensions={linear} complete_matching_orders={matching_orders} "
              f"distinct_full_tables={len(tables)} rank_certified={len(tables)} "
              f"total_tree_leaves={leaves} max_depth={depth}")
    print("ALL FULL-TABLE COUNTS VERIFIED")


if __name__ == "__main__":
    main()
