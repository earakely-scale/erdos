"""Exact split and conditional probability checks for S7girth7.md."""

import argparse
import itertools
import math
import random
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so the verification assertions execute.")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from s7_beyond import (
    adjacency, bipartition, bits, c5_control, cycle_edges, edges, odd_cycles,
    odd_girth, pivots, rule_from_orders, submasks, vertices,
)
from s7_prefix_extension import brute_projection, check_small_prefixes, compare_extension
from s7_prefix_extension import first_induced, mask_of as edge_mask


def cycle_data(adj):
    return [(mask, tuple(edge_mask((u, cycle[i - 1])) for i, u in enumerate(cycle)))
            for cycle, mask in odd_cycles(adj)]


@dataclass
class Prefix:
    support: int
    a: int
    b: int
    ends: int
    boundary: int
    first_a: int
    payers: int
    early: tuple


def find_prefix(n, order, cycles):
    """Stop when the listed edges themselves first contain an odd cycle."""
    ordered = tuple(map(edge_mask, order))
    rank = {edge: i for i, edge in enumerate(ordered)}
    finish = min(max(rank[e] for e in cycle) for _, cycle in cycles)
    ends, early = ordered[finish], ordered[:finish]
    support = 0
    for edge in early:
        support |= edge
    assert ends & ~support == 0
    # Test bipartiteness of the *induced* graph on the support after removing ends.
    if any(mask & ~support == 0 and ends not in cycle for mask, cycle in cycles):
        return None
    cut_adj = adjacency(n, [pair for pair in order if edge_mask(pair) != ends])
    (a, b), _ = bipartition(cut_adj, support)
    if ends & b:
        a, b = b, a
    assert ends & a == ends and all(e & a and e & b for e in early)
    mask, cycle = min(((m, c) for m, c in cycles if all(rank[e] <= finish for e in c)),
                      key=lambda item: len(item[1]))
    k = len(cycle) // 2
    assert k >= 3 and ends in cycle and (mask & b).bit_count() == k
    boundary = sum(e & b for e in cycle if e != ends and e & ends)
    assert boundary.bit_count() == 2
    u = early[0] & a
    neighbours = 0
    for e in early:
        if e & u:
            neighbours |= e & b
    payers = (mask & b) & ~neighbours
    assert payers.bit_count() >= 1 + bool(u & ends)
    assert all(sum(bool(v & e) for e in early) >= 2 for v in bits(mask & b))
    return Prefix(support, a, b, ends, boundary, u, payers, early)


class Rule:
    def __init__(self, adj, order, vertex_order, prefix):
        self.full = (1 << len(adj)) - 1
        self.prefix = prefix
        self.structures = [edge_mask(e) for e in order] + [1 << v for v in vertex_order]
        self.winner = rule_from_orders(adj, order, vertex_order)
        self.pv = pivots(len(adj), self.winner)
        # The caches are scoped to this rule.
        self.anchors = lru_cache(None)(self.make_anchors)
        self.eligible = lru_cache(None)(self.make_eligible)
        self.family = lru_cache(None)(self.make_family)
        if prefix:
            for x, winner in enumerate(self.winner):
                if x & prefix.boundary:
                    fixed = x & ~prefix.a
                    chosen = 0
                    forced = 0
                    for vertex in self.anchors(fixed):
                        forced |= vertex
                        if x & vertex:
                            chosen = vertex
                            break
                    assert winner & prefix.a == chosen and self.pv[x] & prefix.a == forced

    def make_anchors(self, fixed):
        p = self.prefix
        assert fixed & p.boundary and fixed & p.a == 0
        result = []
        for structure in self.structures:
            if structure == p.ends or structure & ~(fixed | p.a):
                continue
            a = structure & p.a
            if not a:
                break
            assert a.bit_count() == 1
            if a not in result:
                result.append(a)
        return tuple(result)

    def make_eligible(self, by):
        eligible = 0
        for edge in self.prefix.early:
            if edge & by:
                eligible |= edge & self.prefix.a
        return eligible

    def make_family(self, fixed, by):
        p = self.prefix
        anchors = self.anchors(fixed)
        eligible = self.eligible(by)
        if eligible:
            stop = next((i for i, v in enumerate(anchors) if v & eligible), len(anchors))
            before = anchors[:stop]
            prefix = sum(before)
            predecessors = tuple(sum(before[:j]) for j in range(stop))
            return eligible, prefix, predecessors
        assert not by and (fixed & p.b) == p.b and anchors[0] == p.first_a
        assert sum(anchors) == p.a
        later = max(bits(p.ends), key=anchors.index)
        before = sum(anchors[:anchors.index(later)])
        assert before.bit_count() >= (1 if p.first_a & p.ends else 2)
        return later, before, ()


def empty_count(mask, shared, size):
    """Number of assignments omitting mask from a specified copy."""
    return 0 if mask & shared else size >> mask.bit_count()


class VertexOrders:
    """Pack the independent singleton-order cases in separate 16-bit integer fields."""

    def __init__(self, adj):
        n = len(adj)
        edge_masks = [edge_mask(e) for e in edges(adj)]
        independent = [x for x in range(1, 1 << n) if all(x & e != e for e in edge_masks)]
        orders = itertools.permutations(range(n))
        profiles = {}
        for order in orders:
            signature = bytes(next(v for v in order if x & (1 << v)) for x in independent)
            profiles.setdefault(signature, order)
        self.profiles = len(profiles)
        self.unit = ((1 << (16 * self.profiles)) - 1) // 65535
        self.guard = self.unit << 15
        self.singleton = {x: [0] * n for x in independent}
        self.samples = []
        for i, (signature, order) in enumerate(profiles.items()):
            lane = 1 << (16 * i)
            for x, v in zip(independent, signature):
                self.singleton[x][v] |= lane
            if i in (0, self.profiles // 2, self.profiles - 1):
                self.samples.append((16 * i, order))

    def pivot_table(self, adj, order):
        n = len(adj)
        edge_winner = rule_from_orders(adj, order, ())
        table = []
        for x in range(1 << n):
            columns = []
            for v in range(n):
                forced = x | (1 << v)
                winner = edge_winner[forced]
                if winner:
                    columns.append(self.unit if winner & (1 << v) else 0)
                else:
                    columns.append(self.singleton[forced][v])
            table.append(columns)
        for shift, vertex_order in self.samples:
            reference = pivots(n, rule_from_orders(adj, order, vertex_order))
            for x, row in enumerate(table):
                assert sum(((col >> shift) & 1) << v for v, col in enumerate(row)) == reference[x]
        return table

    def le(self, value, bound):
        # Each field is below 2^15. Its high bit survives this subtraction iff value <= bound.
        return (self.guard + bound * self.unit - value) & self.guard == self.guard


def check_pattern(rule, shared, stats, packed=None, lanes=None):
    p = rule.prefix
    full, pv = rule.full, rule.pv
    diff = full ^ shared
    splits = 1 << diff.bit_count()
    stats["patterns"] += 1
    stats["splits"] += splits
    if p is None:
        total = sum((pv[shared | s] & pv[full ^ s]).bit_count() for s in submasks(diff))
        assert total <= 2 * splits, (shared, total, splits)
        stats["outside criterion"] += 1
        return

    le = lanes.le if lanes else int.__le__
    outside = full ^ p.support
    ia, ib = shared & p.a, shared & p.b
    denom = 1 << (p.a & diff).bit_count()
    bchoices = 1 << (p.b & diff).bit_count()
    for so in submasks(outside & diff):
        xo, yo = (shared & outside) | so, outside ^ so
        sum_a = sum_all = mono = paid = 0
        for sb in submasks(p.b & diff):
            bx, by = ib | sb, p.b ^ sb
            xfixed, yfixed = xo | bx, yo | by
            # With a sole b on one side, keep the larger side first for the deficit.
            if not bx & p.boundary or (by & p.boundary and by.bit_count() > bx.bit_count()):
                xfixed, yfixed = yfixed, xfixed
                bx, by = by, bx
            group, before, predecessors = rule.family(xfixed, by)
            if packed:
                # On C7 each mixed assignment has a path neighbour on both sides.
                # Its first eligible anchor and all predecessors precede every singleton.
                early_anchors = rule.eligible(bx)
                if by:
                    assert group & early_anchors
                else:
                    assert early_anchors == p.a
                assert before & ~early_anchors == 0
            first_sum = rest_sum = all_sum = ready = candidate_sum = 0
            singleton = not ib and by.bit_count() == 1 and bool(by & p.payers)
            if singleton:
                assert group.bit_count() >= 2 and before & p.first_a
            for sa in submasks(p.a & diff):
                xa, ya = ia | sa, p.a ^ sa
                x, y = xfixed | xa, yfixed | ya
                if packed:
                    columns = [s & t for s, t in zip(packed[x], packed[y])]
                    possible = sum(1 << i for i, col in enumerate(columns) if col)
                    first_sum += sum(columns[i] for i in vertices(group))
                    rest_sum += sum(columns[i] for i in vertices(p.a ^ group))
                    all_sum += sum(columns)
                else:
                    possible = pv[x] & pv[y]
                    first_sum += (possible & group).bit_count()
                    rest_sum += (possible & (p.a ^ group)).bit_count()
                    all_sum += possible.bit_count()
                assert not possible & outside
                ready += not xa & before
                if by:
                    available = 0 if ya & group else pv[x] & before
                    candidate_sum += available.bit_count()
                    assert not (possible & group and xa & before)
                    assert not (possible & (p.a ^ group) & ~available)
                elif xa & before:
                    assert not possible & group
            assert ready == empty_count(before, ia, denom)
            assert le(first_sum, ready)
            if by:
                assert candidate_sum == sum(empty_count(group | old, ia, denom)
                                            for old in predecessors)
                assert le(rest_sum, candidate_sum)
                assert le(first_sum + rest_sum, denom)
                if singleton:
                    assert le(4 * (first_sum + rest_sum), 3 * denom)
                    paid += 1
            else:
                assert le(rest_sum, denom)
                factor = 2 if p.first_a & p.ends else 4
                assert factor * ready <= denom
                mono += 1
            sum_a += first_sum + rest_sum
            sum_all += all_sum
        assert mono == (0 if ib else 2)
        assert paid == (0 if ib else 2 * p.payers.bit_count())
        assert le(sum_a, denom * bchoices)
        assert le(sum_all - sum_a, denom * bchoices)
        assert le(sum_all, 2 * denom * bchoices)
        stats["monochrome families"] += mono
        stats["paying families"] += paid


def exhaustive_cycle():
    n = 7
    cycle = cycle_edges(n)
    adj = adjacency(n, cycle)
    cycles = cycle_data(adj)
    lanes = VertexOrders(adj)
    assert lanes.profiles == 1512
    # Every proper induced subgraph is bipartite. The two orientations of a
    # split have the same count, so fixing one exclusive vertex halves this check.
    full = (1 << n) - 1
    proper = []
    proper_splits = 0
    for support in range(full):
        colours, _ = bipartition(adj, support)
        classes = [tuple(vertices(part)) for part in colours]
        for shared in submasks(support):
            diff = support ^ shared
            rows = [(shared | s, support ^ s) for s in submasks(diff & (diff - 1))]
            proper.append((classes, rows))
            proper_splits += len(rows) * (2 if diff else 1)
    assert proper_splits == 4 ** n - 3 ** n and len(proper) == 3 ** n - 2 ** n
    stats = Counter()
    for initial in itertools.permutations(cycle[:-1]):
        order = (*initial, cycle[-1])
        prefix = find_prefix(n, order, cycles)
        rule = Rule(adj, order, range(n), prefix)
        packed = lanes.pivot_table(adj, order)
        for shared in range(1 << n):
            check_pattern(rule, shared, stats, packed, lanes)
        for classes, rows in proper:
            for colour in classes:
                total = sum(packed[x][v] & packed[y][v] for x, y in rows for v in colour)
                assert lanes.le(total, len(rows))
        stats["projection families"] += compare_extension(
            adj, order, cycles, range(1 << n), rule.pv, packed, lanes)
    count = math.factorial(n - 1)
    assert stats["splits"] == count * 3 ** n
    assert stats["patterns"] == count * 2 ** n and not stats["outside criterion"]
    print(f"C7: {count} edge orders up to rotation; all 7! singleton orders in "
          f"{lanes.profiles} exact profiles; all {math.factorial(n)**2:,} labelled rules.")
    print(f"  {2**n} intersections and {3**n} splits per rule; "
          f"{stats['splits'] * n * math.factorial(n):,} labelled full-support rule/split pairs.")
    print(f"  Including absent vertices: all {3**n} patterns and {4**n} splits per rule, "
          f"{math.factorial(n)**2 * 4**n:,} labelled rule/split pairs.", flush=True)
    print(f"  {stats['projection families']} projected bounds compared across all singleton "
          "profiles on the normalized edge orders.", flush=True)


def survey(name, extra, rules, patterns, rng, support_rng):
    n = 1 + max(max(e) for e in extra)
    adj = adjacency(n, cycle_edges(7) + extra)
    cycles = cycle_data(adj)
    assert odd_girth(adj) == 7
    all_edges = edges(adj)
    principal = [tuple(sorted(e)) for e in cycle_edges(7)]
    planted = principal + [e for e in all_edges if e not in principal]
    full = (1 << n) - 1
    stats = Counter()
    seen = set()
    for j in range(rules + 1):
        order = rng.sample(all_edges, len(all_edges)) if j else planted
        vertex_order = rng.sample(range(n), n)
        signature = (tuple(order), tuple(vertex_order))
        assert signature not in seen
        seen.add(signature)
        prefix = find_prefix(n, order, cycles)
        assert prefix or len(cycles) > 1
        if prefix:
            stats["covered orders"] += 1
            stats["proper prefix supports"] += prefix.support != full
        rule = Rule(adj, order, vertex_order, prefix)
        intersections = set(rng.sample(range(1 << n), patterns)) | {0, full}
        if prefix:
            intersections.add(full ^ prefix.support)
        for shared in sorted(intersections):
            try:
                check_pattern(rule, shared, stats)
            except AssertionError as exc:
                raise AssertionError(f"{name}: edges={order}, vertices={vertex_order}, "
                                     f"shared={shared:#x}") from exc
        stats["projection families"] += compare_extension(adj, order, cycles, intersections, rule.pv)
        # Uniform three-state patterns, excluding full supports tested above.
        proper = set()
        while len(proper) < patterns:
            value = support_rng.randrange(3 ** n)
            shared = diff = 0
            for v in range(n):
                value, state = divmod(value, 3)
                if state == 2:
                    shared |= 1 << v
                elif state == 1:
                    diff |= 1 << v
            if shared | diff != full:
                proper.add((shared, diff))
        for shared, diff in proper:
            support = shared | diff
            total = sum((rule.pv[shared | s] & rule.pv[support ^ s] & support).bit_count()
                        for s in submasks(diff))
            assert total <= 2 << diff.bit_count()
            stats["proper splits"] += 1 << diff.bit_count()
    assert stats["monochrome families"] and stats["paying families"]
    print(f"{name} (n={n}, {len(cycles)} odd cycles): {rules} random rules + 1 cycle-first")
    print(f"  prefix criterion {stats['covered orders']}/{rules+1} orders "
          f"({stats['proper prefix supports']} proper supports); "
          f"{stats['patterns']} patterns, {stats['splits']} splits.")
    print(f"  {stats['monochrome families']} monochrome and {stats['paying families']} paying "
          f"families; {stats['outside criterion']} patterns checked directly outside the criterion.",
          flush=True)
    print(f"  {stats['projection families']} comparisons to the small induced-support bound "
          "with exterior assignments fixed.", flush=True)
    print(f"  Proper supports: {(rules+1)*patterns} sampled patterns, "
          f"{stats['proper splits']} splits.", flush=True)


def bridge_example():
    """The labelled bridge graph and edge priority list in S7girth7.md §4."""
    graph = cycle_edges(7) + [(u + 7, v + 7) for u, v in cycle_edges(7)] + [(0, 7)]
    adj = adjacency(14, graph)
    early = [(0, 1), (7, 8), (2, 3), (9, 10), (4, 5), (11, 12), (5, 6), (12, 13),
             (1, 2), (3, 4), (0, 6)]
    return adj, early + [pair for pair in edges(adj) if pair not in early]


def uncovered_order():
    """One order on two disjoint odd cycles misses both sufficient conditions."""
    adj, order = bridge_example()
    cycles = cycle_data(adj)
    assert find_prefix(14, order, cycles) is None
    assert first_induced(order, cycles)[2].bit_count() == 13
    pv = pivots(14, rule_from_orders(adj, order, range(14)))
    full = (1 << 14) - 1
    peak = 0
    for shared in range(full + 1):
        total = sum((pv[shared | s] & pv[full ^ s]).bit_count() for s in submasks(full ^ shared))
        peak = max(peak, total << shared.bit_count())
    assert Fraction(peak, full + 1) == 2
    print("Scope example: first induced support has 13 vertices, both criteria miss; "
          "all 16,384 intersections have average at most 2 for this one rule.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", choices=("all", "cycle", "prefix", "sample"),
                        default="all")
    parser.add_argument("--rules", type=int, default=100, help="random rules per survey graph")
    parser.add_argument("--patterns", type=int, default=200, help="sampled intersections per rule")
    parser.add_argument("--seed", type=int, default=5307007)
    args = parser.parse_args()
    if args.rules < 1 or not 1 <= args.patterns <= 2048:
        parser.error("require positive --rules and 1 <= --patterns <= 2048")
    c5_control()
    if args.mode in ("all", "cycle"):
        exhaustive_cycle()
    if args.mode in ("all", "prefix"):
        brute_projection()
        for name, n, extra in (("C7", 7, []), ("C7 with a leaf", 8, [(7, 0)]),
                               ("C7 with a twin", 8, [(7, 0), (7, 2)])):
            check_small_prefixes(name, adjacency(n, cycle_edges(7) + extra))
        uncovered_order()
    if args.mode in ("all", "sample"):
        rng = random.Random(args.seed)
        support_rng = random.Random(args.seed + 1)
        print(f"Seed {args.seed}; {args.patterns} sampled intersections per rule.", flush=True)
        fixtures = [
            ("C7 with a path", [(0, 7), (7, 8), (8, 9), (9, 10)]),
            ("C7 with a square and a leaf", [(0, 7), (7, 8), (8, 9), (9, 0), (8, 10)]),
            ("C7 with K2,3 at a vertex", list(itertools.product((2, 7), (8, 9, 10)))),
            ("C7 with two squares", [(1, 7), (7, 8), (8, 9), (9, 1),
                                      (4, 10), (10, 11), (11, 12), (12, 4)]),
            ("Two overlapping seven-cycles", [(0, 7), (7, 2), (0, 8), (8, 9), (9, 10)]),
            ("Two seven-cycles joined by a bridge",
             [(7 + u, 7 + v) for u, v in cycle_edges(7)] + [(0, 7)]),
        ]
        for name, extra in fixtures:
            survey(name, extra, args.rules, args.patterns, rng, support_rng)
    print("All checks passed.")


if __name__ == "__main__":
    main()
