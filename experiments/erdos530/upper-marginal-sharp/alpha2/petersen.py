#!/usr/bin/env python3
"""Whole-cube rank certificates for sampled maximum-matching rules on K5."""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import random
from struct import pack
import sys
from time import process_time

if not __debug__:
    raise SystemExit("run without -O so that the certificate checks execute")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import girth5 as cert


# Vertices of the Petersen graph are the ten edges of K5, in lexicographic order.
EDGES = tuple(combinations(range(5), 2))
N = len(EDGES)
PETERSEN = tuple(sum(1 << j for j, edge in enumerate(EDGES) if u not in edge and v not in edge)
                 for u, v in EDGES)
PAIRS = tuple((1 << i) | (1 << j) for i, j in combinations(range(N), 2)
              if len(set(EDGES[i] + EDGES[j])) == 4)
SINGLES = tuple(1 << i for i in range(N))


def largest_matchings():
    """List every largest matching directly from the pairs of disjoint K5 edges."""
    return [tuple(s for s in PAIRS if x & s == s)
            or tuple(s for s in SINGLES if x & s)
            or (0,) for x in range(1 << N)]


def check_table(options, table, witness, abstract):
    """Check cardinality and the stated tiebreak independently on every retained set."""
    if abstract:
        pairs, singles = witness
        order = [(1 << i) | (1 << j) for i, j in pairs] + [1 << i for i in singles]
        priority = {s: -i for i, s in enumerate(order)}
    else:
        priority = {s: sum(w for j, w in enumerate(witness) if s >> j & 1)
                    for s in PAIRS + SINGLES}
        assert all(len({priority[s] for s in group}) == len(group) for group in (SINGLES, PAIRS))
    priority[0] = 0
    assert len(table) == len(options) == 1024
    assert all(table[x] == max(group, key=priority.__getitem__) for x, group in enumerate(options))


class BoxTrace(cert.Statistics):
    def __init__(self):
        super().__init__()
        self.axes = {}

    def record_split(self, path, axis):
        super().record_split(path, axis)
        self.axes[path] = axis

    def tree(self, path=()):
        """Preorder encoding: an axis digit followed by its left and right trees, or a dot."""
        if path not in self.axes:
            return "."
        axis = self.axes[path]
        return str(axis) + self.tree(path + ((axis, 0),)) + self.tree(path + ((axis, 1),))


def check_boxes(f, witness, values, bound):
    stats = BoxTrace()
    try:
        ok = cert.check_rule(PETERSEN, f, witness, values, bound, stats, axes=range(N))
        assert all(t == Fraction(1, 2) for _, t in stats.locations)
        return ok, stats, "midpoints"
    except cert.InsufficientGrid as err:
        print(f"insufficient midpoint grid: {err}")
        stats = BoxTrace()
        ok = cert.check_rule(PETERSEN, f, witness, values, bound, stats)
        return ok, stats, "adaptive"


def sample(args):
    assert len(PAIRS) == 15 and all(mask.bit_count() == 3 for mask in PETERSEN)
    assert cert.alpha.is_triangle_free(PETERSEN) and cert.alpha.odd_girth(PETERSEN) == 5
    options = largest_matchings()
    groups = cert.split_patterns(N)
    size = len(options)
    print(f"Petersen adj={PETERSEN} max_matchings={len(PAIRS)} retained_sets={size}")
    print(f"seed={args.seed} distinct_rules_per_family={args.rules} bound={args.bound} "
          f"fixed_midpoint_grid={2**N} boxes")
    print("family rule tree_leaves depth min_root_slack full_retention_slack grid split_tree")
    for mode, family in enumerate(("max_a", "edge_first")):
        rng = random.Random(2 * args.seed + mode)
        counts, depths, grid_types = Counter(), Counter(), Counter()
        digest = sha256()
        start = process_time()
        worst = None
        for i, (f, witness) in enumerate(cert.sample_rules(PETERSEN, args.rules, rng, mode)):
            check_table(options, f, witness, mode)
            digest.update(pack("<1024H", *f))
            values = cert.root_values(groups, f)
            if i == 0:
                cert.check_root(PETERSEN, f, values)
            root_slack = args.bound - Fraction(max(values), size)
            corner_slack = args.bound - Fraction(values[-1], size)
            assert corner_slack == args.bound - f[-1].bit_count() == args.bound - 2
            ok, stats, grid = check_boxes(f, witness, values, args.bound)
            if not ok:
                print(f"verified violation family={family} rule={i}")
                return 1
            rules, _, cuts, depth = stats.counts()
            tree = stats.tree()
            assert rules == 1 and len(tree) == 2 * cuts + 1 and tree.count(".") == cuts + 1
            counts[cuts + 1] += 1
            depths[depth] += 1
            grid_types[grid] += 1
            worst = root_slack if worst is None else min(worst, root_slack)
            print(f"{family} {i} {cuts+1} {depth} {root_slack} {corner_slack} {grid} {tree}")
        elapsed = process_time() - start
        print(f"{family} tables_checked={sum(counts.values())} sha256={digest.hexdigest()} "
              f"min_root_slack={worst} cpu_s={elapsed:.3f} ms_per_rule={1000*elapsed/args.rules:.3f}")
        print(f"{family} leaf_hist={dict(sorted(counts.items()))} depth_hist={dict(sorted(depths.items()))} "
              f"grid_counts={dict(grid_types)}")
    print("ALL VERIFIED")
    return 0


def regression():
    """Replay three published n=8 rows and certify their common 128-box grid."""
    expected = {85: ((84, 137, 2), (22, 24, 2)), 97: ((86, 176, 3), (27, 35, 2)),
                407: ((95, 287, 5), (42, 55, 2))}
    graphs = cert.alpha.tf_graphs(8)
    groups = cert.split_patterns(8)
    assert len(graphs) == 410
    for i, expected_stats in expected.items():
        adj = graphs[i]
        assert cert.alpha.odd_girth(adj) == 5
        for mode, target in enumerate(expected_stats):
            rng = random.Random((530 * len(graphs) + i) * 2 + mode)
            ref, fixed = cert.Statistics(), cert.Statistics()
            for f, witness in cert.sample_rules(adj, 100, rng, mode):
                values = cert.root_values(groups, f)
                assert cert.check_rule(adj, f, witness, values, Fraction(2), ref)
                assert cert.check_rule(adj, f, witness, values, Fraction(2), fixed, axes=range(1, 8))
            assert ref.counts() == (100, *target) and fixed.counts()[0] == 100
            print(f"n=8 graph={i} abstract={bool(mode)} split_rules,cuts,depth={target} "
                  "fixed_128_boxes=100/100")
    print("ALL VERIFIED")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    survey = commands.add_parser("sample")
    survey.add_argument("--rules", type=int, default=256)
    survey.add_argument("--seed", type=int, default=530)
    survey.add_argument("--bound", type=Fraction, default=Fraction(2))
    commands.add_parser("regression")
    args = parser.parse_args()
    if args.command == "regression":
        return regression()
    if args.rules <= 0:
        parser.error("--rules must be positive")
    return sample(args)


if __name__ == "__main__":
    sys.exit(main())
