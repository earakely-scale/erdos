#!/usr/bin/env python3
"""Exact rank-bound tests for complements of eight-vertex graphs of odd girth five.

sample draws distinct generic maximum-a and abstract edge-first rules on each H.
exhaustive enumerates every edge-first rule on C5 plus three isolated vertices,
and decides which of these rules come from generic vertex weights.
The nine-vertex experiment imports the same rule, coefficient and grid checks.
Use --bound 199/100 for the negative control. Python standard library only.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations
from math import lcm, prod
from pathlib import Path
import random
import sys
from time import monotonic, process_time
from typing import NamedTuple

if not __debug__:
    raise SystemExit("run without -O so that the certificate checks execute")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import alpha2_check as alpha
from graphs import to_graph6  # alpha2_check imports the accepted search/graphs.py
from linegraph.lg_check import bern_coeffs, bern_eval
from s7_check import split_sums
from search.near1 import lp_feasible, row


N = 8
SIZE = 1 << N
FULL = SIZE - 1


class Cube(NamedTuple):
    size: int
    strides: list[int]
    index: list[int]
    corners: list[tuple[int, int]]
    triples: list[list[tuple[int, int, int]]]


@cache
def cube(n):
    """Indices of the degree-two tensor in n variables (little-endian base 3)."""
    size = 1 << n
    strides = [3**v for v in range(n)]
    index = [sum(step for v, step in enumerate(strides) if mask >> v & 1) for mask in range(size)]
    full = size - 1
    corners = [(full, 2 * index[full])] + [(m, 2 * index[m]) for m in range(full)]
    triples = [[(i, i + step, i + 2 * step) for i in range(3**n) if i // step % 3 == 0]
               for step in strides]
    return Cube(size, strides, index, corners, triples)


def split_patterns(n=N):
    """Group unordered pairs of copies by the sum of their indicator vectors."""
    layout = cube(n)
    pairs = [[] for _ in range(3**n)]
    for x, y in combinations_with_replacement(range(layout.size), 2):
        pairs[layout.index[x] + layout.index[y]].append((x, y))
    groups = []
    for group in pairs:
        x, y = group[0]
        # For D nonempty every unordered split has two orientations. For D
        # empty the single diagonal pair is its own reverse.
        assert len(group) == 1 << max(0, (x ^ y).bit_count() - 1)
        groups.append((x | y, group, layout.size // len(group)))
    return groups


def root_values(groups, f):
    """Bernstein coefficients of S on the full cube, with common denominator len(f)."""
    pivots = alpha.pivots(len(f).bit_length() - 1, f)
    return [scale * sum((pivots[x] & pivots[y] & union).bit_count() for x, y in group)
            for union, group, scale in groups]


def check_root(adj, f, values):
    """Compare all coefficients, the full-support split sums, and a direct interior value."""
    # lg_check enumerates the oriented splits of each ternary pattern. With
    # bound 0 its slack coefficients are those of -S, at the same scale.
    n, size = len(adj), len(f)
    full, index = size - 1, cube(n).index
    assert bern_coeffs(f, n, full, 0) == [-value for value in values]
    pv = alpha.pivots(n, f)
    for both, total in enumerate(split_sums(n, pv)):
        singles = full ^ both
        assert values[index[full] + index[both]] == total * (size >> singles.bit_count())
    maximum, both = alpha.full_support_max(n, pv)
    assert max(values[index[full] + k] for k in index) == maximum * size
    assert values[index[full] + index[both]] == maximum * size
    numerators = list(range(1, n + 1))
    pi = [Fraction(k, n + 1) for k in numerators]
    assert bern_eval(values, n, pi) / size == alpha.S_exact(adj, f, numerators, n + 1)
    return maximum


def subinterval(path, axis):
    """Index and denominator of the left endpoint, with right endpoint (index+1)/den."""
    index, den = 0, 1
    for v, side in path:
        if v == axis:
            index = 2 * index + side
            den *= 2
    return index, den


def bisect(values, axis, n=N):
    """de Casteljau at the midpoint; both children have four times the denominator."""
    left, right = [0] * len(values), [0] * len(values)
    for i, j, k in cube(n).triples[axis]:
        a, b, c = values[i], values[j], values[k]
        mid = a + 2 * b + c
        left[i], left[j], left[k] = 4 * a, 2 * (a + b), mid
        right[i], right[j], right[k] = mid, 2 * (b + c), 4 * c
    return left, right


def direct_value(f, pi):
    """Evaluate S at a possibly boundary point by conditioning on v being present."""
    total = Fraction(0)
    for v, retention in enumerate(pi):
        bit = 1 << v
        gamma = sum(prod(p if x >> u & 1 else 1 - p
                         for u, p in enumerate(pi) if u != v)
                    for x in range(len(f)) if not x & bit and f[x | bit] & bit)
        total += retention * (2 - retention) * gamma**2
    return total


class Statistics:
    def __init__(self):
        self.histogram = Counter()
        self.locations = Counter()
        self.parents = Counter()
        self.depth = 0
        self.peak = 0

    def record_split(self, path, axis):
        start, den = subinterval(path, axis)
        self.locations[axis, Fraction(2 * start + 1, 2 * den)] += 1
        self.parents[("lower", "upper")[path[-1][1]] if path else "root"] += 1
        self.depth = max(self.depth, len(path) + 1)

    def merge(self, other):
        self.histogram.update(other.histogram)
        self.locations.update(other.locations)
        self.parents.update(other.parents)
        self.depth = max(self.depth, other.depth)
        self.peak = max(self.peak, other.peak)

    def counts(self):
        rules = sum(self.histogram.values())
        cuts = sum(k * v for k, v in self.histogram.items())
        return rules, rules - self.histogram[0], cuts, self.depth

    def report(self, name):
        rules, affected, cuts, depth = self.counts()
        assert cuts == sum(self.locations.values()) == sum(self.parents.values())
        print(f"{name} rules={rules} split_rules={affected} cuts={cuts} max_depth={depth} "
              f"max_root_S={Fraction(self.peak, SIZE)} "
              f"cuts_per_rule={dict(sorted(self.histogram.items()))}")
        print(f"cut parents={dict(sorted(self.parents.items()))}")
        for axis in range(N):
            locations = [(str(p), v) for (u, p), v in sorted(self.locations.items()) if u == axis]
            print(f"axis={axis} midpoint_counts={locations}")
        grid = [sorted(p for u, p in self.locations if u == axis) for axis in range(N)]
        print("common grid interiors:", [[str(x) for x in cuts] for cuts in grid],
              "boxes=", prod(len(cuts) + 1 for cuts in grid))


class InsufficientGrid(Exception):
    """A coefficient is still negative on the requested fixed subdivision."""


def certify(values, bound, stats, axes=None, n=N):
    """Return an exact violating corner, or certify every leaf and record its splits."""
    layout = cube(n)
    den = bound.denominator * layout.size
    slack = [bound.numerator * layout.size - bound.denominator * x for x in values]
    stack = [(slack, ())]
    cuts = 0
    while stack:
        coeff, path = stack.pop()
        worst = min(coeff)
        if worst >= 0:
            continue
        for mask, idx in layout.corners:
            if coeff[idx] < 0:
                pi = []
                for v in range(n):
                    start, divisions = subinterval(path, v)
                    pi.append(Fraction(start + ((mask >> v) & 1), divisions))
                return pi, bound - Fraction(coeff[idx], den * 4**len(path))
        if len(path) >= 40:
            raise ArithmeticError(f"uncertified box at depth 40: {path}")
        idx = coeff.index(worst)
        middle = [v for v, step in enumerate(layout.strides) if idx // step % 3 == 1]
        if axes is not None:
            used = {v for v, _ in path}
            middle = [v for v in middle if v in axes and v not in used]
            if not middle:
                # Every remaining cut preserves this coefficient on an endpoint face.
                raise InsufficientGrid(f"path={path} index={idx} "
                                       f"slack={Fraction(worst, den * 4**len(path))}")
        # The dyadic checker in ../exact7/bernstein.py uses this same criterion.
        axis = max(middle, key=lambda v: coeff[idx - layout.strides[v]] + coeff[idx + layout.strides[v]])
        stats.record_split(path, axis)
        left, right = bisect(coeff, axis, n)
        stack.extend(((right, path + ((axis, 1),)), (left, path + ((axis, 0),))))
        cuts += 1
    stats.histogram[cuts] += 1
    return None


def check_rule(adj, f, witness, values, bound, stats, crosscheck=False, axes=None):
    stats.peak = max(stats.peak, max(values))
    if crosscheck:
        check_root(adj, f, values)
    try:
        bad = certify(values, bound, stats, axes, len(adj))
    except InsufficientGrid as err:
        raise InsufficientGrid(f"H_adj={list(adj)} witness={witness} {err}") from err
    if bad is None:
        return True
    pi, value = bad
    assert direct_value(f, pi) == value > bound
    if isinstance(witness, list):  # generic weights
        assert all(f[x] == alpha.rule_direct(adj, witness, x) for x in range(len(f)))
    print(f"VIOLATION H_adj={list(adj)} witness={witness} "
          f"pi={[str(x) for x in pi]} S={value} bound={bound}")
    # On the negative control also give a strictly interior witness.
    if bound == Fraction(199, 100):
        near_one = [Fraction(999, 1000)] * len(adj)
        interior = direct_value(f, near_one)
        assert interior == alpha.S_exact(adj, f, [999] * len(adj), 1000) > bound
        print(f"interior pi=(999/1000)^{len(adj)} S={interior} > {bound}")
    return False


class MidpointGrids:
    """Which subsets of the eight coordinate midplanes certify every rule seen?"""

    def __init__(self):
        self.possible = set(range(SIZE))
        self.failed = {}

    def check(self, values, bound, rule_id):
        if max(values) <= bound * SIZE:
            return
        # Within this rule, any grid containing the cuts of a successful tree
        # certifies it. Across rules, one failure excludes that grid and all
        # its coarsenings. Only the remaining cases need another traversal.
        sufficient = []
        for mask in sorted(self.possible, key=lambda m: (m.bit_count(), m)):
            if mask not in self.possible or any((mask & proof) == proof for proof in sufficient):
                continue
            axes = [v for v in range(N) if mask >> v & 1]
            stats = Statistics()
            try:
                violation = certify(values, bound, stats, axes)
            except InsufficientGrid as err:
                self.failed[mask] = (rule_id, str(err))
                self.possible = {m for m in self.possible if (m & mask) != m}
            else:
                # This rule has already passed the unrestricted whole-box check.
                assert violation is None
                assert all(p == Fraction(1, 2) for _, p in stats.locations)
                used = sum(1 << v for v, _ in stats.locations)
                assert used & mask == used
                sufficient.append(used)

    def report(self):
        def axes(mask):
            return tuple(v for v in range(N) if mask >> v & 1)

        assert all((m | (1 << v)) in self.possible for m in self.possible for v in range(N))
        minimal = sorted(m for m in self.possible
                         if all((m ^ (1 << v)) not in self.possible for v in axes(m)))
        failed = sorted(m for m in range(SIZE) if m not in self.possible and
                        all((m | (1 << v)) in self.possible for v in axes(FULL ^ m)))
        print(f"midpoint grids={SIZE} passing={len(self.possible)} "
              f"minimum_axes={min((m.bit_count() for m in minimal), default=None)}")
        print("inclusion-minimal certifying axis sets:", [axes(m) for m in minimal])
        for mask in failed:
            rule_id, witness = self.failed[mask]
            print(f"maximal insufficient axes={axes(mask)} {rule_id} {witness}")


def cycle_and_isolates():
    return tuple((1 << ((i + 1) % 5)) | (1 << ((i - 1) % 5)) for i in range(5)) + (0, 0, 0)


def control(groups):
    # Accepted C5 witness from s7_check.py, with three lower-priority isolates.
    adj = cycle_and_isolates()
    weights = [486850, 341915, 87249, 239551, 586191, 3, 2, 1]
    f = alpha.rule(adj, weights)
    maximum = check_root(adj, f, root_values(groups, f))
    assert maximum == Fraction(17, 8)
    print(f"C5 + 3K1 full-support control: maximum={maximum} (all 256 patterns checked)")


def sample_rules(adj, count, rng, abstract):
    seen = set()
    for _ in range(max(1000, 100 * count)):
        if abstract:
            edges = alpha.edges(adj)
            order = list(range(len(adj)))
            rng.shuffle(edges)
            rng.shuffle(order)
            witness = (edges, order)
            f = alpha.rule_from_orders(adj, edges, order)
        else:
            witness = alpha.generic_a(adj, rng)
            f = alpha.rule(adj, witness)
        key = tuple(f)
        if key not in seen:
            seen.add(key)
            yield f, witness
            if len(seen) == count:
                return
    raise ValueError(f"found only {len(seen)} distinct rules of {count} requested")


def sample(args, groups):
    graphs = alpha.tf_graphs(N)
    nonbipartite = [(i, h) for i, h in enumerate(graphs) if not alpha.bipartite(h)]
    girths = Counter(alpha.odd_girth(h) for _, h in nonbipartite)
    assert len(graphs) == 410 and len(nonbipartite) == 107 and girths == {5: 104, 7: 3}
    selected = [(i, h) for i, h in nonbipartite if alpha.odd_girth(h) == 5]
    print(f"n=8 triangle_free={len(graphs)} nonbipartite={len(nonbipartite)} "
          f"girths={dict(sorted(girths.items()))} selected={len(selected)}")
    print(f"seed={args.seed} distinct rules per graph and family={args.rules} bound={args.bound}")
    totals = [Statistics(), Statistics()]
    grids = MidpointGrids() if args.grids else None
    checks = 0
    tables = sha256()
    for i, adj in selected:
        if args.graph is not None and i != args.graph:
            continue
        start = process_time()
        row_counts = []
        for mode, total in enumerate(totals):
            stats = Statistics()
            rng = random.Random((args.seed * len(graphs) + i) * 2 + mode)
            tables.update(i.to_bytes(2, "big") + bytes([mode]))
            for j, (f, witness) in enumerate(sample_rules(adj, args.rules, rng, mode)):
                tables.update(bytes(f))
                values = root_values(groups, f)
                try:
                    ok = check_rule(adj, f, witness, values, args.bound, stats, crosscheck=j == 0,
                                    axes=args.axes)
                except InsufficientGrid as err:
                    family = ("maximum-a", "abstract")[mode]
                    raise InsufficientGrid(f"graph={i} family={family} rule={j} {err}") from err
                if not ok:
                    return 1
                if grids is not None:
                    family = ("maximum-a", "abstract")[mode]
                    grids.check(values, args.bound, f"graph={i} family={family} rule={j}")
            checks += 1
            total.merge(stats)
            row_counts.append(stats.counts()[1:])
        print(f"graph={i} H={to_graph6(adj)} edges={len(alpha.edges(adj))} "
              f"max_a={row_counts[0]} abstract={row_counts[1]} cpu_s={process_time()-start:.3f}",
              flush=True)
    if not checks:
        raise ValueError(f"graph {args.graph} is outside the odd-girth-five list")
    for name, stats in zip(("maximum-a", "abstract"), totals):
        stats.report(name)
    if grids is not None:
        grids.report()
    print(f"full-support and direct rational cross-checks={checks+1} (includes control)")
    print(f"sample rule tables sha256={tables.hexdigest()}")
    return 0


def core_orders(adj):
    """All normalized core orders, with an exact weight witness when feasible."""
    edges = alpha.edges(adj)
    first = (0, 1)
    tail = [e for e in edges if e != first]
    for order in permutations(range(5)):
        if order.index(2) > order.index(4):
            continue
        vertices = [1 << v for v in order]
        vertex_rows = [row(x, y, 5) for x, y in zip(vertices, vertices[1:])]
        for rest in permutations(tail):
            ranked = (first,) + rest
            masks = [(1 << u) | (1 << v) for u, v in ranked]
            rows = vertex_rows + [row(x, y, 5) for x, y in zip(masks, masks[1:])]
            point = lp_feasible(rows, 5)
            if point is not None:
                assert all(sum(w * a for w, a in zip(r, point)) >= 1 for r in rows)
            yield order, ranked, point


def extend_weights(point, order):
    """Keep the solved core inequalities and put the three isolates into their slots."""
    # Normalize the minimum core gap to at least four and leave room below it.
    weights = [4 * (1 + x) for x in point] + [0, 0, 0]
    # Work upwards; between consecutive core weights at most three slots are needed.
    last = 0
    for v in reversed(order):
        if v >= 5:
            weights[v] = last + 1
        assert weights[v] > last
        last = weights[v]
    # A common positive scale clears the rational simplex witness denominators.
    scale = lcm(*(w.denominator for w in weights))
    return [int(w * scale) for w in weights]


def cycle_symmetries():
    """Maps on vertex masks for all permutations preserving C5 + 3K1."""
    maps = []
    for sign in (1, -1):
        for shift in range(5):
            for tail in permutations(range(5, N)):
                perm = [(shift + sign * v) % 5 for v in range(5)] + list(tail)
                image = [sum(1 << perm[v] for v in range(N) if x >> v & 1)
                         for x in range(SIZE)]
                inverse = [0] * SIZE
                for x, y in enumerate(image):
                    inverse[y] = x
                maps.append((image, inverse))
    assert len(maps) == 60
    return maps


def normalized_rule(f, maps):
    # A top edge, the orientation of its reflection, and a total isolate order.
    pins = [(FULL, (1 << 0) | (1 << 1))]
    pins += [((1 << u) | (1 << v), 1 << u) for u, v in ((2, 4), (5, 6), (6, 7))]
    candidates = [(image, inverse) for image, inverse in maps
                  if all(image[f[inverse[x]]] == y for x, y in pins)]
    (image, inverse), = candidates
    return bytes(image[f[inverse[x]]] for x in range(SIZE))


def exhaustive(args, groups):
    adj = cycle_and_isolates()
    graph_id = alpha.tf_graphs(N).index(alpha.canon(adj))
    assert alpha.odd_girth(adj) == 5
    print(f"C5 + 3K1 graph={graph_id} adj={list(adj)} bound={args.bound}")
    representatives, weighted = {}, {}
    core_count = feasible = 0
    slots = list(combinations(range(N), 5))
    enumeration_start = process_time()
    for core, edges, point in core_orders(adj):
        core_count += 1
        feasible += point is not None
        for positions in slots:
            chosen, isolated = iter(core), iter((5, 6, 7))
            order = [next(chosen) if i in positions else next(isolated) for i in range(N)]
            f = alpha.rule_from_orders(adj, edges, order)
            key = bytes(f)
            representatives.setdefault(key, (edges, order))
            if point is not None:
                weights = extend_weights(point, order)
                assert f == alpha.rule(adj, weights)
                weighted.setdefault(key, weights)
    maps = cycle_symmetries()
    assert all(normalized_rule(f, maps) == f for f in representatives)
    for mode, collection in enumerate((weighted, representatives)):
        rng = random.Random(530 + mode)
        for f, _ in sample_rules(adj, 1000, rng, mode):
            assert normalized_rule(f, maps) in collection
    print(f"normalized core order pairs={core_count} feasible={feasible} interleavings={len(slots)} "
          f"orbit_size={len(maps)} generic_reps={len(weighted)} "
          f"generic_labelled={len(maps)*len(weighted)} abstract_reps={len(representatives)} "
          f"abstract_labelled={len(maps)*len(representatives)} "
          f"enumeration_cpu_s={process_time()-enumeration_start:.3f}", flush=True)
    print("1,000 independently drawn labelled rules per family normalized into their lists")
    for name, tables in (("generic", weighted), ("abstract", representatives)):
        digest = sha256()
        for f in sorted(tables):
            digest.update(f)
        print(f"{name} representative tables sha256={digest.hexdigest()}")
    generic_stats, abstract_stats = Statistics(), Statistics()
    start = process_time()
    for j, (f, order) in enumerate(sorted(representatives.items())):
        stats = Statistics()
        if not check_rule(adj, f, weighted.get(f, order), root_values(groups, f), args.bound, stats,
                          crosscheck=j % 100 == 0, axes=args.axes):
            return 1
        abstract_stats.merge(stats)
        if f in weighted:
            generic_stats.merge(stats)
    generic_stats.report("C5 + 3K1 generic representatives")
    abstract_stats.report("C5 + 3K1 all abstract representatives")
    print(f"certificate_cpu_s={process_time()-start:.3f}")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    survey = commands.add_parser("sample")
    survey.add_argument("--rules", type=int, default=100)
    survey.add_argument("--seed", type=int, default=530)
    survey.add_argument("--graph", type=int, help="sample one index in the canonical 410-graph list")
    survey.add_argument("--grids", action="store_true",
                        help="test all 256 choices of which coordinate midplanes to use")
    for sub in (survey, commands.add_parser("exhaustive")):
        sub.add_argument("--bound", type=Fraction, default=Fraction(2))
        sub.add_argument("--axes", nargs="*", type=int, choices=range(N),
                         help="allow only one midpoint per listed axis, as a fixed grid")
    args = parser.parse_args()
    if args.mode == "sample" and args.rules < 1:
        parser.error("--rules must be positive")
    if args.mode == "sample" and args.grids and args.axes is not None:
        parser.error("use --grids to search all midpoint grids, or --axes to test one")
    start, cpu = monotonic(), process_time()
    groups = split_patterns()
    control(groups)
    if args.axes is not None:
        print(f"fixed midpoint grid axes={sorted(set(args.axes))}")
    try:
        rc = (sample if args.mode == "sample" else exhaustive)(args, groups)
    except InsufficientGrid as err:
        print(f"INSUFFICIENT GRID {err}")
        rc = 2
    print(("ALL VERIFIED", "VIOLATION VERIFIED", "UNCERTIFIED ON THIS GRID")[rc])
    print(f"wall_s={monotonic()-start:.3f} cpu_s={process_time()-cpu:.3f} rc={rc}")
    return rc


if __name__ == "__main__":
    sys.exit(main())
