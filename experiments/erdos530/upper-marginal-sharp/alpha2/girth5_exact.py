#!/usr/bin/env python3
"""Generic maximum-cardinality rules on complements of triangle-free graphs.

project samples whole nonedge-orientation orbits. exact exhausts every orbit
of the selected eight-vertex graphs and certifies each distinct rule. count
accepts a triangle-free graph6. control cross-checks all graphs of orders 4 and 5.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import lcm
from pathlib import Path
import random
from struct import pack
import sys
from time import process_time

import numpy as np

if not __debug__:
    raise SystemExit("run without -O so the certificate checks execute")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import girth5 as cert
from girth5_n9 import census
from linegraph.enum_star import decide, dot, generic, relabel_table
from search.graphs import automorphisms, from_graph6


@cache
def vertex_orders(n):
    """Full order -> bit i indicating that the lower-labelled vertex of pair i wins."""
    pairs = tuple(combinations(range(n), 2))
    ranks = {}
    for order in permutations(range(n)):
        position = [0] * n
        for i, v in enumerate(order):
            position[v] = i
        ranks[order] = sum(1 << j for j, (u, v) in enumerate(pairs) if position[u] < position[v])
    return pairs, ranks


@cache
def ordered_witnesses(n):
    """Generic integer witnesses in decreasing order; uncovered signs still go to exact LP."""
    rng = random.Random(530)
    bank = []
    for k in range(128):
        gaps = [rng.randrange(1, 256) if k % 2 else 1 << rng.randrange(12) for _ in range(n)]
        bank.append(generic(tuple(sum(gaps[i:]) for i in range(n))))
    return bank


@cache
def positive_samples(n, i, j, u, v):
    return sum(1 << k for k, w in enumerate(ordered_witnesses(n))
               if w[i] + w[j] > w[u] + w[v])


def feasible(rows):
    """Return an integer witness or a subset of the rows proved infeasible."""
    try:
        weights, dual = decide(rows)
        return weights, frozenset(r for r, _ in dual)
    except AssertionError:
        # If the proposed primal or dual failed its check, decide the same
        # system with the accepted rational-simplex fallback.
        point = cert.lp_feasible(rows, len(rows[0]))
        if point is None:
            return None, frozenset(rows)
        scale = lcm(*(x.denominator for x in point))
        weights = generic(tuple(1 + int(scale * x) for x in point))
        assert all(dot(r, weights) > 0 for r in rows)
        return weights, frozenset()


class Enumerator:
    def __init__(self, adj):
        assert cert.alpha.is_triangle_free(adj)
        self.adj = adj
        self.n = len(adj)
        pairs, self.ranks = vertex_orders(self.n)
        self.nonedges = [(j, u, v) for j, (u, v) in enumerate(pairs) if not adj[u] >> v & 1]
        self.mask = sum(1 << j for j, _, _ in self.nonedges)
        edges = [(u, v) for u, v in pairs if adj[u] >> v & 1]
        edge_masks = {(u, v): (1 << u) | (1 << v) for u, v in edges}
        supports = {s | t for s, t in combinations(edge_masks.values(), 2) if not s & t}
        self.contests = [tuple(e for e in edges if edge_masks[e] & x == edge_masks[e])
                         for x in sorted(supports)]
        self.edge_masks = edge_masks
        if self.n <= 8:
            # One low bit per retained mask (one byte per winner), so multiplying
            # a disjoint set of positions by its winner writes all those bytes.
            self.positions = {s: sum(1 << (8 * x) for x in range(1 << self.n) if x & s == s)
                              for s in [0, *(1 << v for v in range(self.n)), *edge_masks.values()]}
        self.group = automorphisms(adj)
        self.maps = [tuple(sum(1 << p[v] for v in range(self.n) if x >> v & 1)
                           for x in range(1 << self.n)) for p in self.group]
        inverse = {p: i for i, p in enumerate(self.group)}
        inverse_ids = [inverse[tuple(p.index(v) for v in range(self.n))] for p in self.group]
        first = {}
        for order, rank in self.ranks.items():
            first.setdefault(rank & self.mask, order)
        self.orbits = {}
        self.normalize = {}
        for key in sorted(first):
            if key in self.normalize:
                continue
            order = first[key]
            stabilizer = []
            for i, p in enumerate(self.group):
                image = self.ranks[tuple(p[v] for v in order)] & self.mask
                self.normalize[image] = key, inverse_ids[i]
                if image == key:
                    stabilizer.append(i)
            self.orbits[key] = order, stabilizer
        assert self.normalize.keys() == first.keys()
        assert sum(len(self.group) // len(s) for _, s in self.orbits.values()) == len(first)
        self.extensions = {key: [] for key in self.orbits}
        for order, rank in self.ranks.items():
            key = rank & self.mask
            if key in self.extensions:
                self.extensions[key].append(tuple(order.index(v) for v in range(self.n)))

    def table(self, weights):
        if self.n > 8:
            return tuple(cert.alpha.rule(self.adj, weights))
        free, table = self.positions[0], 0
        edges = sorted(self.edge_masks, key=lambda e: weights[e[0]] + weights[e[1]], reverse=True)
        for e in edges:
            s = self.edge_masks[e]
            hits = free & self.positions[s]
            table |= hits * s
            free ^= hits
        for v in sorted(range(self.n), key=weights.__getitem__, reverse=True):
            s = 1 << v
            hits = free & self.positions[s]
            table |= hits * s
            free ^= hits
        assert free == 1  # empty retention
        return tuple(table.to_bytes(1 << self.n, 'little'))

    def comparisons(self, key):
        """Transitive singleton order and the still-visible binary edge-sum contests."""
        order, _ = self.orbits[key]
        smaller = [1 << v for v in range(self.n)]
        for j, u, v in self.nonedges:
            high, low = (u, v) if key >> j & 1 else (v, u)
            smaller[high] |= 1 << low
        for v in reversed(order):
            for u in order:
                if u != v and smaller[u] >> v & 1:
                    smaller[u] |= smaller[v]

        base = []
        for u in order:
            lower = smaller[u] ^ (1 << u)
            # Only covers are needed in the LP. Every other inequality is a directed path.
            indirect = 0
            for v in order:
                if lower >> v & 1:
                    indirect |= smaller[v] ^ (1 << v)
            for v in order:
                if (lower & ~indirect) >> v & 1:
                    base.append(cert.row(1 << u, 1 << v, self.n))

        def dominates(e, f):
            i, j = e
            u, v = f
            return ((smaller[i] >> u & smaller[j] >> v & 1)
                    or (smaller[i] >> v & smaller[j] >> u & 1))

        signs = []
        for edges in self.contests:
            top = [e for e in edges if not any(dominates(f, e) for f in edges if f != e)]
            # Incident H-edges differ by two nonadjacent endpoints, already ordered.
            assert 1 <= len(top) <= 2
            if len(top) == 2:
                s, t = (self.edge_masks[e] for e in top)
                assert not s & t
                signs.append((s, t))
        weights = generic(tuple(m.bit_count() for m in smaller))
        assert all(dot(r, weights) > 0 for r in base)
        return base, signs, weights

    def rules(self, key):
        """Yield (integer witness, canonical table within this orientation, labelled orbit size)."""
        base, pairs, initial = self.comparisons(key)
        rows = [cert.row(s, t, self.n) for s, t in pairs]
        stabilizer = self.orbits[key][1]
        excluded = [[] for _ in pairs]
        bank = ordered_witnesses(self.n)
        extensions = self.extensions[key]
        positive = [0] * len(pairs)
        upper_sets = set()
        endpoints = [tuple(v for edge in (s, t) for v in range(self.n) if edge >> v & 1)
                     for s, t in pairs]
        for i, position in enumerate(extensions):
            prefix = 0
            for v in sorted(range(self.n), key=position.__getitem__)[:-1]:
                prefix |= 1 << v
                upper_sets.add(prefix)
            for j, ends in enumerate(endpoints):
                bits = positive_samples(self.n, *(position[v] for v in ends))
                positive[j] |= bits << (i * len(bank))
        cuts = sorted(upper_sets)
        profiles = {}
        for r, (s, t) in zip(rows, pairs):
            profile = tuple((s & u).bit_count() - (t & u).bit_count() for u in cuts)
            profiles[r] = profile
            profiles[tuple(-x for x in r)] = tuple(-x for x in profile)

        def short_obstruction(r, active):
            # Modulo a constant, every allowed weight is a positive combination
            # of its proper prefix indicators. A sum of strict rows must be positive.
            for i, s in enumerate(active):
                total = tuple(a + b for a, b in zip(profiles[r], profiles[s]))
                if max(total) <= 0:
                    return frozenset((r, s))
                for t in active[:i]:
                    if all(a + b <= 0 for a, b in zip(total, profiles[t])):
                        return frozenset((r, s, t))
            return None

        def visit(j, active, weights, available):
            if j == len(pairs):
                if available:
                    k = (available & -available).bit_length() - 1
                    e, b = divmod(k, len(bank))
                    weights = tuple(bank[b][v] for v in extensions[e])
                assert all(dot(r, weights) > 0 for r in active)
                table = self.table(weights)
                assert all((table[s | t] == s) == (dot(r, weights) > 0)
                           for (s, t), r in zip(pairs, rows))
                assert self.ranks[tuple(sorted(range(self.n), key=weights.__getitem__,
                                               reverse=True))] & self.mask == key
                fixed = 0
                for i in stabilizer:
                    if i == 0:  # the graph automorphism search starts with the identity
                        fixed += 1
                        continue
                    other = relabel_table(table, self.maps[i])
                    if other < table:
                        return
                    fixed += other == table
                assert fixed and len(self.group) % fixed == 0
                yield weights, table, len(self.group) // fixed
                return
            for r, candidates in ((rows[j], available & positive[j]),
                                  (tuple(-x for x in rows[j]), available & ~positive[j])):
                new = active + (r,)
                if candidates:
                    yield from visit(j + 1, new, None, candidates)
                    continue
                if weights is not None and dot(r, weights) > 0:
                    yield from visit(j + 1, new, weights, 0)
                    continue
                chosen = frozenset(new)
                if any(core <= chosen for core in excluded[j]):
                    continue
                core = short_obstruction(r, active)
                if core is not None:
                    excluded[j].append(core)
                    continue
                other, support = feasible(tuple(base) + new)
                if other is None:
                    # Base rows are fixed throughout this orientation.
                    excluded[j].append(support & chosen)
                else:
                    yield from visit(j + 1, new, other, 0)

        assert self.group[0] == tuple(range(self.n))
        yield from visit(0, (), initial, (1 << (len(bank) * len(extensions))) - 1)

    def normalized_sample(self, weights):
        order = tuple(sorted(range(self.n), key=weights.__getitem__, reverse=True))
        key, i = self.normalize[self.ranks[order] & self.mask]
        table = relabel_table(cert.alpha.rule(self.adj, weights), self.maps[i])
        return min(relabel_table(table, self.maps[j]) for j in self.orbits[key][1])


class DepthLimit(Exception):
    pass


class BoxStatistics(cert.Statistics):
    def __init__(self):
        super().__init__()
        self.splits = []

    def record_split(self, path, axis):
        if len(path) >= 6:
            raise DepthLimit(path)
        self.splits.append((path, axis))
        super().record_split(path, axis)


def sparse_grid(roots, axes):
    """Replay girth5.certify on negative entries. Other lines stay nonnegative after a cut."""
    strides = cert.cube(cert.N).strides
    negative = {int(i): 2 * cert.SIZE - int(roots[i]) for i in np.flatnonzero(roots > 2 * cert.SIZE)}

    def visit(get, bad, allowed, depth):
        if not bad:
            return 0, depth
        if depth == 6:
            raise DepthLimit
        idx = min(bad, key=lambda i: (bad[i], i))
        middle = [v for v in allowed if idx // strides[v] % 3 == 1]
        if not middle:
            raise cert.InsufficientGrid
        axis = max(middle, key=lambda v: get(idx - strides[v]) + get(idx + strides[v]))
        step = strides[axis]
        remaining = tuple(v for v in allowed if v != axis)
        lines = {}

        def line(base):
            if base not in lines:
                triple = [get(base + d * step) for d in range(3)]
                lines[base] = cert.bisect(triple, 0, n=1)
            return lines[base]

        children = [{}, {}]
        for base in {i - (i // step % 3) * step for i in bad}:
            for side, triple in enumerate(line(base)):
                for d, value in enumerate(triple):
                    if value < 0:
                        children[side][base + d * step] = value

        def child(side, i):
            d = i // step % 3
            return line(i - d * step)[side][d]

        left, dl = visit(lambda i: child(0, i), children[0], remaining, depth + 1)
        right, dr = visit(lambda i: child(1, i), children[1], remaining, depth + 1)
        return 1 + left + right, max(dl, dr)

    return visit(lambda i: 2 * cert.SIZE - int(roots[i]), negative, tuple(axes), 0)


class Certificate:
    """Sum the accepted unordered split groups in integer arrays, then use its midpoint checker."""
    def __init__(self, reference=False, show_fallbacks=False):
        self.reference = reference
        self.show_fallbacks = show_fallbacks
        self.groups = cert.split_patterns()
        others = cert.split_patterns(cert.N - 1)
        self.scale = np.array([2 * k for _, _, k in others], dtype=np.uint16)
        counts = np.array([len(pairs) for _, pairs, _ in others])
        self.starts = np.cumsum(counts) - counts
        xy = np.array([pair for _, pairs, _ in others for pair in pairs])
        self.x, self.y = xy.T
        y = np.arange(cert.SIZE // 2)
        self.forced = [((y >> v) << (v + 1)) | (1 << v) | (y & ((1 << v) - 1))
                       for v in range(cert.N)]
        self.flags = [bytes((x >> v) & 1 for x in range(cert.SIZE)) for v in range(cert.N)]

    @lru_cache(maxsize=2048)
    def vertex_roots(self, v, selected):
        """Contribution of a single winner indicator to every unordered split sum."""
        pivots = np.frombuffer(selected, dtype=np.uint8)[self.forced[v]]
        terms = pivots[self.x] & pivots[self.y]
        gamma_squared = np.add.reduceat(terms, self.starts, dtype=np.uint16) * self.scale
        # In coordinate v the Bernstein triple of pi_v(2-pi_v) is (0, 1, 1).
        out = np.zeros(3 ** cert.N, dtype=np.uint16)
        out.reshape(-1, 3, 3 ** v)[:, 1:, :] = gamma_squared.reshape(-1, 1, 3 ** v)
        return out

    def check(self, adj, weights, table, crosscheck=False):
        data = bytes(table)
        roots = self.vertex_roots(0, data.translate(self.flags[0])).copy()
        for v in range(1, cert.N):
            roots += self.vertex_roots(v, data.translate(self.flags[v]))
        encoded = roots.astype('<u2', copy=False).tobytes()
        fixed = range(1, cert.N)
        try:
            sparse = sparse_grid(roots, fixed)
        except (cert.InsufficientGrid, DepthLimit):
            sparse = None
        if sparse is not None and not (crosscheck or self.reference):
            return "grid", *sparse, encoded, True
        values = roots.tolist()
        if crosscheck or self.reference:
            assert tuple(cert.alpha.rule(adj, weights)) == tuple(table)
            assert values == cert.root_values(self.groups, table)
            if crosscheck:
                cert.check_root(adj, table, values)
        for label, axes in (("grid", fixed), ("adaptive", None)):
            stats = BoxStatistics()
            try:
                bad = cert.certify(values, Fraction(2), stats, axes)
            except (cert.InsufficientGrid, DepthLimit) as err:
                if axes is None:
                    raise RuntimeError(f"uncertified at depth 6: H={cert.to_graph6(adj)} "
                                       f"weights={weights} path={err}") from err
                continue
            if bad is not None:
                pi, value = bad
                assert cert.direct_value(table, pi) == value > 2
                raise RuntimeError(f"violation: H={cert.to_graph6(adj)} weights={weights} "
                                   f"pi={pi} value={value}")
            _, _, cuts, depth = stats.counts()
            assert sparse == ((cuts, depth) if axes is not None else None)
            full_midpoints = True
            if axes is None and any(t != Fraction(1, 2) for _, t in stats.locations):
                try:
                    assert cert.certify(values, Fraction(2), cert.Statistics(), range(cert.N)) is None
                except cert.InsufficientGrid:
                    full_midpoints = False
            if axes is None and self.show_fallbacks:
                record = dict(H=cert.to_graph6(adj), weights=weights, splits=stats.splits,
                              table_sha256=sha256(data).hexdigest(), full_grid=full_midpoints)
                print("fallback " + json.dumps(record, sort_keys=True), flush=True)
            return label, cuts, depth, encoded, full_midpoints


def project(idx, enum, checker, args):
    """Uniformly sample orientation orbits without replacement and exhaust each chosen orbit."""
    rng = random.Random(args.seed + idx)
    population = len(enum.orbits)
    keys = rng.sample(sorted(enum.orbits), min(args.pilot, population))
    classes = labelled = 0
    start = process_time()
    for key in keys:
        for _, _, size in enum.rules(key):
            classes += 1
            labelled += size
    enum_s = process_time() - start
    cert_s = 0.0
    for _ in range(args.timing):
        w = cert.alpha.generic_a(enum.adj, rng)
        table = cert.alpha.rule(enum.adj, w)
        start = process_time()
        checker.check(enum.adj, w, table)
        cert_s += process_time() - start
    scale = population / len(keys)
    estimate = round(classes * scale)
    return dict(id=idx, H=cert.to_graph6(enum.adj), aut=len(enum.group), orbits=population,
                pilot=len(keys), pilot_classes=classes, pilot_labelled=labelled,
                classes=estimate, labelled=round(labelled * scale),
                cert_ms=round(1000 * cert_s / args.timing, 3),
                cpu_s=round(enum_s * scale + cert_s / args.timing * estimate, 2))


def exact(idx, enum, checker, args):
    rng = random.Random(args.seed + idx)
    wanted = set()
    start = process_time()
    for i in range(args.samples):
        w = cert.alpha.generic_a(enum.adj, rng)
        if i == 0:
            assert cert.alpha.rule(enum.adj, w) == [
                cert.alpha.rule_direct(enum.adj, w, x) for x in range(cert.SIZE)]
        wanted.add(enum.normalized_sample(w))
    sampled = len(wanted)
    digest = sha256()
    methods = Counter()
    classes = labelled = leaves = depth = all_midpoints = 0
    for key in sorted(enum.orbits):
        for w, table, size in enum.rules(key):
            method, cuts, d, roots, full = checker.check(enum.adj, w, table, crosscheck=classes == 0)
            wanted.discard(table)
            digest.update(bytes(table))
            digest.update(pack('<IIII', size, int(method == "adaptive"), cuts, d))
            digest.update(roots)
            classes += 1
            labelled += size
            leaves += cuts + 1
            depth = max(depth, d)
            methods[method] += 1
            all_midpoints += full
    assert not wanted, f"{len(wanted)} sampled classes missing on graph {idx}"
    if idx == 12:
        assert (classes, labelled) == (612, 36720)
    return dict(id=idx, H=cert.to_graph6(enum.adj), aut=len(enum.group), orbits=len(enum.orbits),
                classes=classes, labelled=labelled, leaves=leaves, depth=depth,
                grid=methods['grid'], adaptive=methods['adaptive'], full_grid=all_midpoints, samples=args.samples,
                distinct_sampled=sampled, sha256=digest.hexdigest(),
                cpu_s=round(process_time() - start, 3))


def small_control(n):
    """Independent full-order enumeration for every triangle-free graph of order four or five."""
    fixed = [cert.row(1 << i, 1 << (i + 1), n) for i in range(n - 1)]
    # With decreasing weights the only undecided comparison on four distinct
    # ranks is the outer pair versus the two middle ranks.
    planes = [cert.row((1 << i) | (1 << l), (1 << j) | (1 << k), n)
              for i, j, k, l in combinations(range(n), 4)]
    weights = []
    for signs in product((1, -1), repeat=len(planes)):
        rows = fixed + [tuple(s * x for x in r) for s, r in zip(signs, planes)]
        point = cert.lp_feasible(rows, n)
        if point is not None:
            scale = lcm(*(x.denominator for x in point))
            w = generic(tuple(1 + int(scale * x) for x in point))
            assert all(dot(r, w) > 0 for r in rows)
            weights.append(w)
    for adj in cert.alpha.tf_graphs(n):
        expected = {tuple(cert.alpha.rule(adj, w)) for rank in weights for w in permutations(rank)}
        enum, expanded = Enumerator(adj), set()
        classes = 0
        for key in sorted(enum.orbits):
            for _, f, size in enum.rules(key):
                orbit = {relabel_table(f, m) for m in enum.maps}
                assert len(orbit) == size and expanded.isdisjoint(orbit)
                expanded.update(orbit)
                classes += 1
        assert expected == expanded
        print(f"n={n} H={cert.to_graph6(adj)} rank_chambers={len(weights)} "
              f"classes={classes} labelled={len(expanded)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('project', 'exact', 'count', 'control'))
    parser.add_argument('--graphs', type=int, nargs='+', help='canonical census indices, in run order')
    parser.add_argument('--graph6', help='a triangle-free H for count mode (enumeration only)')
    parser.add_argument('--pilot', type=int, default=16, help='orientation orbits sampled per graph')
    parser.add_argument('--timing', type=int, default=16, help='Bernstein timing samples per graph')
    parser.add_argument('--samples', type=int, default=1000, help='random-a containment checks per exact graph')
    parser.add_argument('--seed', type=int, default=530)
    parser.add_argument('--reference', action='store_true',
                        help='compare every root coefficient and subdivision to unmodified girth5.py')
    parser.add_argument('--show-fallbacks', action='store_true',
                        help='print each adaptive rule and its successful tree of midpoint cuts')
    args = parser.parse_args()
    if min(args.pilot, args.timing) < 1 or args.samples < 0:
        parser.error('pilot and timing must be positive, samples nonnegative')
    if args.mode == 'control':
        if args.graph6 is not None or args.graphs:
            parser.error('control checks all four- and five-vertex graphs')
        for n in (4, 5):
            small_control(n)
        return
    if args.mode == 'count':
        if args.graph6 is None or args.graphs:
            parser.error('count takes one --graph6 code')
        code = args.graph6
        if not code or not all(63 <= ord(c) <= 126 for c in code) or code[0] == '~':
            parser.error('expected a short graph6 encoding')
        n = ord(code[0]) - 63
        if len(code) != 1 + (n * (n - 1) // 2 + 5) // 6:
            parser.error('incorrect graph6 length')
        h = from_graph6(code)
        if cert.to_graph6(h) != code:
            parser.error('invalid graph6 padding')
        if not cert.alpha.is_triangle_free(h):
            parser.error('the rank-two enumeration requires a triangle-free H')
        enum = Enumerator(h)
        classes = labelled = 0
        for key in sorted(enum.orbits):
            for _, _, size in enum.rules(key):
                classes += 1
                labelled += size
        print(f"H={cert.to_graph6(h)} aut={len(enum.group)} classes={classes} labelled={labelled}")
        return
    if args.graph6 is not None:
        parser.error('--graph6 belongs to count mode')
    _, graphs = census(cert.N)
    selected = list(graphs) if args.graphs is None else args.graphs
    if set(selected) - graphs.keys() or len(set(selected)) != len(selected):
        parser.error('choose distinct odd-girth-five graph indices from girth5.md')
    checker = Certificate(args.reference, args.show_fallbacks)
    for idx in selected:
        enum = Enumerator(graphs[idx])
        fn = project if args.mode == 'project' else exact
        print(json.dumps(fn(idx, enum, checker, args), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
