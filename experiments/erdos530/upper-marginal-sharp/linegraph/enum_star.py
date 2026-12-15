#!/usr/bin/env python3
"""Enumerate generic positive maximum-weight matching rules on the named five-vertex graphs.

Import StarEnumerator and iterate rules(orbit_id), or use the orbits and enumerate commands.
Edge, subset and winner indices agree with lg_check.py. See ENUM.md for the completeness proof.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
import json
from math import lcm
from pathlib import Path
import sys
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("run without -O so that all certificates are checked")

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from exact7.cones import subset_sums
from linegraph import lg_check
from search.graphs import automorphisms, is_connected
from search.near1 import bits, row


@cache
def named_graphs():
    """Use the canonical edge lists and within-edge-count numbering of lg_check.tested_graphs."""
    names = {}
    counts = Counter()
    for edges in lg_check.five_vertex_list():
        m = len(edges)
        counts[m] += 1
        names[f"H5:m{m}#{counts[m]}"] = edges
    return names


class StarOrbit(NamedTuple):
    layers: tuple         # successive source matchings, highest weights first
    stabilizer: tuple     # indices in the graph's list of automorphisms


class Rule(NamedTuple):
    weights: tuple
    table: tuple
    orbit_size: int       # number of distinct labelled tables in the full Aut(H) orbit


def relabel_table(table, mask_map):
    result = [0] * len(table)
    for x, winner in enumerate(table):
        result[mask_map[x]] = mask_map[winner]
    return tuple(result)


def generic(weights):
    """Preserve strict integer subset-sum comparisons, breaking every tie in binary."""
    assert all(isinstance(w, int) and w > 0 for w in weights)
    return tuple((w << len(weights)) + (1 << i) for i, w in enumerate(weights))


def dot(r, weights):
    return sum(c * w for c, w in zip(r, weights))


def check_certificate(terms, active):
    """A positive combination of active strict rows is componentwise nonpositive."""
    assert terms and all(isinstance(k, int) and k > 0 and r in active for r, k in terms)
    assert all(sum(k * r[i] for r, k in terms) <= 0 for i in range(len(terms[0][0])))


def decide(rows):
    """One phase-I LP proposes either a point or dual multipliers. Verify each in integers."""
    import numpy as np
    from scipy.optimize import linprog

    # Minimize z subject to D a + z >= 1, a >= 1, z >= 0. A strict positive
    # solution scales to z=0. An infeasible strict system needs z >= 1.
    m = len(rows[0])
    matrix = np.column_stack((-np.asarray(rows), -np.ones(len(rows))))
    result = linprog([0] * m + [1], A_ub=matrix, b_ub=-np.ones(len(rows)),
                     bounds=[(1, None)] * m + [(0, None)], method="highs-ds")
    assert result.success, result.message
    if result.x[-1] < 0.5:
        # Each row has at most four nonzero entries of magnitude one.
        # Rounding 32a loses at most two units of any scaled margin.
        weights = generic(tuple(round(32 * x) for x in result.x[:-1]))
        assert min(weights) > 0 and all(dot(r, weights) > 0 for r in rows)
        return weights, ()

    dual = [(r, Fraction(float(-y)).limit_denominator(10**6))
            for r, y in zip(rows, result.ineqlin.marginals) if y < -1e-10]
    scale = lcm(*(y.denominator for _, y in dual))
    terms = tuple((r, int(scale * y)) for r, y in dual)
    check_certificate(terms, rows)
    return None, terms


class StarEnumerator:
    def __init__(self, name):
        self.edges = named_graphs()[name]
        self.m = len(self.edges)
        self.full = (1 << self.m) - 1
        self.adj = lg_check.line_graph_adj(self.edges)
        self.closed = lg_check.nbr_masks(self.edges)
        self.matchings = lg_check.matchings(self.edges)
        self.options = [tuple(s for s in self.matchings if s & x == s)
                        for x in range(self.full + 1)]
        self.maps = self._automorphism_maps()
        self.orbits = self._star_orbits()

        # A connected union of two disjoint nonempty matchings is an alternating
        # path or even cycle. Two incident edges are already decided by the stars.
        supports = {s | t for s, t in combinations(self.matchings[1:], 2)
                    if not s & t and (s | t).bit_count() >= 3 and is_connected(self.adj, s | t)}
        self.contests = {}
        for x in sorted(supports, key=lambda s: (s.bit_count(), s)):
            assert x.bit_count() in (3, 4)
            self.contests[x] = tuple(s for s in self.options[x]
                                     if not any(s != t and s & t == s for t in self.options[x]))
        pairs = {(t, s) for options in self.contests.values() for t, s in permutations(options, 2)}
        self.injections = {(t, s): tuple(self._injections(t, s)) for t, s in pairs}

    def _injections(self, winner, loser):
        """Verify the additive identities for possible star-order dominance certificates."""
        lost = tuple(bits(loser))
        for image in permutations(bits(winner), len(lost)):
            swaps = frozenset((i, j) for i, j in zip(image, lost) if i != j)
            if any(not self.adj[i] & (1 << j) for i, j in swaps):
                continue
            spare = winner ^ sum(1 << i for i in image)
            terms = [row(1 << i, 1 << j, self.m) for i, j in swaps]
            terms.extend(row(1 << i, 0, self.m) for i in bits(spare))
            assert terms and tuple(map(sum, zip(*terms))) == row(winner, loser, self.m)
            yield swaps

    def _automorphism_maps(self):
        adj = [0] * 5
        for u, v in self.edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        edge_id = {edge: i for i, edge in enumerate(self.edges)}
        maps = []
        for p in automorphisms(adj):
            images = [edge_id[tuple(sorted((p[u], p[v])))] for u, v in self.edges]
            maps.append(tuple(subset_sums(1 << i for i in images)))
        assert len(set(maps)) == len(maps)
        return maps

    def _star_orbits(self):
        """Generate canonical source-layer sequences, reducing by the prefix stabilizer."""
        neighbours = {s: 0 for s in self.matchings}
        for s in self.matchings:
            for i in bits(s):
                neighbours[s] |= self.adj[i]

        def visit(left, allowed, layers, group):
            if not left:
                yield StarOrbit(layers, group)
                return
            for s in self.options[allowed]:
                if not s or any(self.maps[g][s] < s for g in group):
                    continue
                stabilizer = tuple(g for g in group if self.maps[g][s] == s)
                rest = left ^ s
                yield from visit(rest, rest & neighbours[s], layers + (s,), stabilizer)

        return tuple(visit(self.full, self.full, (), tuple(range(len(self.maps)))))

    def layers_of(self, table):
        """Recover the source layers from the winners on incident edge pairs."""
        heavier = [0] * self.m
        for i in range(self.m):
            for j in bits(self.adj[i]):
                pair = (1 << i) | (1 << j)
                assert table[pair] in (1 << i, 1 << j)
                if table[pair] == 1 << j:
                    heavier[i] |= 1 << j
        left, layers = self.full, []
        while left:
            s = sum(1 << i for i in bits(left) if not heavier[i] & left)
            assert s in self.matchings and s, "cyclic or invalid star orders"
            layers.append(s)
            left ^= s
        return tuple(layers)

    def representative(self, table):
        """Convert a labelled full table to the convention used by rules()."""
        layers = self.layers_of(table)
        images = [tuple(p[s] for s in layers) for p in self.maps]
        least = min(images)
        return min(relabel_table(table, p) for p, key in zip(self.maps, images) if key == least)

    def _comparisons(self, layers):
        level = [0] * self.m
        for rank, s in enumerate(layers):
            for i in bits(s):
                level[i] = len(layers) - rank
        base = []
        higher = set()
        for i in range(self.m):
            for j in bits(self.adj[i]):
                assert level[i] != level[j]
                if level[i] > level[j]:
                    higher.add((i, j))
                    base.append(row(1 << i, 1 << j, self.m))

        def dominates(winner, loser):
            # An injection pairs each losing edge with itself or a strictly
            # heavier incident edge. Every unpaired winning edge is positive.
            return any(swaps <= higher for swaps in self.injections[winner, loser])

        fixed, choices = {}, []
        for x, options in self.contests.items():
            live = [s for s in options if not any(t != s and dominates(t, s) for t in options)]
            if len(live) == 1:
                fixed[x] = live[0]
            else:
                assert len(live) == 2 and live[0] | live[1] == x
                choices.append(tuple(live))
        return tuple(base), fixed, choices, generic(level)

    def rules(self, orbit_id, stats=None):
        """Yield one witnessed full table per Aut(H)-class in this star orbit."""
        if not 0 <= orbit_id < len(self.orbits):
            raise ValueError(f"orbit ID outside [0, {len(self.orbits)})")
        orbit = self.orbits[orbit_id]
        base, fixed, choices, first = self._comparisons(orbit.layers)
        positive = [row(s, t, self.m) for s, t in choices]
        negative = [tuple(-v for v in r) for r in positive]
        excluded = [{} for _ in choices]
        if stats is None:
            stats = Counter()

        def record(rows, weights):
            assert min(weights) > 0 and all(dot(r, weights) > 0 for r in rows)
            sums = subset_sums(weights)
            assert len(set(sums)) == len(sums)
            # Definition-level integer argmax, over *all* matchings of *every* X.
            weight_of = sums.__getitem__
            table = tuple(max(options, key=weight_of) for options in self.options)
            assert lg_check.rule(self.edges, self.closed, weights, False) == list(table)
            assert self.layers_of(table) == orbit.layers
            assert all(table[x] == s for x, s in fixed.items())
            for (s, t), r, direct in zip(choices, rows[len(base):], positive, strict=True):
                assert table[s | t] == (s if r == direct else t)
            # Only this stabilizer can map one leaf of this star order to another.
            stabilizer = 0
            for g in orbit.stabilizer:
                image = relabel_table(table, self.maps[g])
                if image < table:
                    stats["symmetry"] += 1
                    return
                stabilizer += image == table
            assert stabilizer and len(self.maps) % stabilizer == 0
            stats["classes"] += 1
            yield Rule(weights, table, len(self.maps) // stabilizer)

        def visit(i, rows, weights):
            if i == len(choices):
                yield from record(rows, weights)
                return
            score = dot(positive[i], weights)
            assert score != 0
            keep, flip = (positive[i], negative[i]) if score > 0 else (negative[i], positive[i])
            yield from visit(i + 1, rows + (keep,), weights)

            other = rows + (flip,)
            active = frozenset(other)
            for core, terms in excluded[i].items():
                if core <= active:
                    check_certificate(terms, active)
                    stats["reused"] += 1
                    return
            witness, terms = decide(other)
            if witness is None:
                core = frozenset(r for r, _ in terms)
                assert flip in core     # the parent has a strictly feasible point
                excluded[i][core] = terms
                stats["farkas"] += 1
            else:
                stats["primal"] += 1
                yield from visit(i + 1, other, witness)

        assert all(dot(r, first) > 0 for r in base)
        yield from visit(0, base, first)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    counts = sub.add_parser("orbits", help="count labelled and canonical star orders")
    counts.add_argument("names", choices=named_graphs(), nargs="+")
    enum = sub.add_parser("enumerate", help="write one JSON object per rule to stdout")
    enum.add_argument("name", choices=named_graphs())
    enum.add_argument("--orbits", nargs=2, type=int, metavar=("FIRST", "STOP"),
                      help="half-open interval of zero-based orbit IDs (default: all)")
    args = parser.parse_args()
    if args.command == "orbits":
        for name in args.names:
            graph = StarEnumerator(name)
            labelled = sum(len(graph.maps) // len(o.stabilizer) for o in graph.orbits)
            print(f"{name} Aut={len(graph.maps)} labelled_star_orders={labelled} "
                  f"star_orbits={len(graph.orbits)}")
        return
    graph = StarEnumerator(args.name)
    lo, hi = args.orbits or (0, len(graph.orbits))
    if not 0 <= lo < hi <= len(graph.orbits):
        parser.error(f"--orbits must be a nonempty subinterval of [0, {len(graph.orbits)})")
    for orbit_id in range(lo, hi):
        for result in graph.rules(orbit_id):
            print(json.dumps(dict(graph=args.name, orbit=orbit_id, weights=result.weights,
                                  table=result.table, orbit_size=result.orbit_size),
                             separators=(",", ":")))


if __name__ == "__main__":
    main()
