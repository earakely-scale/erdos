"""Exact checks for the alternating-set inequality in D.md. Standard library only."""

import argparse
import itertools
import math
import random
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so that the verification assertions execute.")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from alpha2_check import pivots, rule_from_orders
from s7search.search import definition_tables


def submasks(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub - 1) & mask


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


class Cycle:
    """Normalize the last edge to {n-1, 0} by rotation. The path runs from 0 to n-1."""

    def __init__(self, n):
        self.n = n
        self.full = (1 << n) - 1
        self.a = sum(1 << v for v in range(0, n, 2))
        self.b = self.full ^ self.a
        self.ends = 1 | (1 << (n - 1))
        self.boundary = 2 | (1 << (n - 2))
        self.edges = [(v, (v + 1) % n) for v in range(n)]
        self.adj = [(1 << ((v - 1) % n)) | (1 << ((v + 1) % n)) for v in range(n)]

    def tables(self, order, vertices):
        assert order[-1] == self.n - 1
        winner = rule_from_orders(self.adj, [self.edges[e] for e in order], vertices)
        return winner, pivots(self.n, winner)

    def random_order(self, rng):
        return (*rng.sample(range(self.n - 1), self.n - 1), self.n - 1)


def split_rows(cycle, for_bound=False):
    """Keep one orientation of each complementary pair at each intersection."""
    edge_masks = [(1 << u) | (1 << v) for u, v in cycle.edges]
    edged = [any(x & e == e for e in edge_masks) for x in range(cycle.full + 1)]
    rows = []
    for both in range(cycle.full + 1):
        diff = cycle.full ^ both
        ordinary, exceptional = [], []
        for s in submasks(diff & (diff - 1)):
            x, y = both | s, cycle.full ^ s
            if not for_bound or (edged[x] and edged[y]):
                ordinary.append((x, y))
            else:
                assert edged[x] or edged[y]
                exceptional.append((x, y) if edged[y] else (y, x))
        rows.append((ordinary, exceptional))
    return rows


def peak(cycle, rows, order, vertices, *, check_d):
    """Compute every intersection. An empty vertex list requests the vertex-order-free bound."""
    winner, pv = cycle.tables(order, vertices)
    restricted = [mask & cycle.a for mask in pv]
    picked = [mask & cycle.a for mask in winner]
    maximum = -1
    witness = None
    for both, (ordinary, exceptional) in enumerate(rows):
        total = sum((restricted[x] & restricted[y]).bit_count() for x, y in ordinary)
        for x, y in exceptional:
            # x is edgeless. At most its chosen singleton and the y-exclusive
            # members of y's winning edge can contribute.
            total += bool(x & restricted[y]) + (picked[y] & ~x).bit_count()
        if both != cycle.full:
            total *= 2
        scaled = total << both.bit_count()
        if check_d and scaled > 1 << cycle.n:
            kind = "upper bound" if not vertices else "exact counterexample"
            value = Fraction(scaled, 1 << cycle.n)
            raise AssertionError(f"{kind}: C{cycle.n} edges={order} vertices={vertices} "
                                 f"I={both:#x} value={value}")
        if scaled > maximum:
            maximum, witness = scaled, both
    return Fraction(maximum, 1 << cycle.n), witness


def report_fibres(n, count, counters):
    kinds = ("mixed", "single", "mono", "swaps")
    assert all(counters[key] for key in kinds)
    print(f"C{n} conditional lemmas: {count} rules, "
          + " ".join(f"{key}={counters[key]}" for key in kinds), flush=True)


def exhaustive(seed):
    rng = random.Random(seed)
    for n in (5, 7, 9):
        cycle = Cycle(n)
        rows = split_rows(cycle, for_bound=True)
        counters = Counter()
        maximum, count = 0, 0
        for prefix in itertools.permutations(range(n - 1)):
            order = (*prefix, n - 1)
            value, _ = peak(cycle, rows, order, (), check_d=(n >= 7))
            maximum = max(maximum, value)
            if n >= 7:
                check_fibres(cycle, order, tuple(rng.sample(range(n), n)), counters)
            count += 1
        assert count == math.factorial(n - 1)
        assert maximum == (Fraction(19, 16) if n == 5 else 1)
        print(f"C{n} vertex-free bound: {count} edge orders up to rotation, "
              f"{count << n} order/intersection pairs, maximum {maximum}", flush=True)
        if n >= 7:
            report_fibres(n, count, counters)

    cycle = Cycle(5)
    rows = split_rows(cycle)
    best = None
    count = 0
    counters = Counter()
    for prefix in itertools.permutations(range(4)):
        order = (*prefix, 4)
        for vertices in itertools.permutations(range(5)):
            value, both = peak(cycle, rows, order, vertices, check_d=False)
            if best is None or value > best[0]:
                best = value, order, vertices, both
            check_fibres(cycle, order, vertices, counters)
            count += 1
    value, order, vertices, both = best
    assert value == Fraction(9, 8) and count == 2880
    _, pv = definition_tables(order, vertices)
    diff = cycle.full ^ both
    raw = sum((pv[both | s] & pv[cycle.full ^ s] & cycle.a).bit_count()
              for s in submasks(diff))
    assert Fraction(raw, 1 << diff.bit_count()) == value
    print(f"C5 exact: {count} edge/vertex orders up to rotation, maximum {value}; "
          f"edges={order} vertices={vertices} I={both:#x} raw={raw}/{1 << diff.bit_count()}",
          flush=True)
    assert both == 0
    fibre_sums = []
    for by in sorted(submasks(cycle.b)):
        bx = cycle.b ^ by
        fibre_sums.append(sum((pv[bx | s] & pv[by | (cycle.a ^ s)] & cycle.a).bit_count()
                              for s in submasks(cycle.a)))
    assert fibre_sums == [12, 6, 6, 12]
    print(f"C5 witness: B_Y = empty, {{1}}, {{3}}, B gives {fibre_sums} over 8 each", flush=True)
    report_fibres(5, count, counters)


def samples(seed):
    rng = random.Random(seed)
    for n, count in ((11, 1000), (13, 100)):
        cycle = Cycle(n)
        rows = split_rows(cycle)
        seen = set()
        maximum = 0
        counters = Counter()
        while len(seen) < count:
            order = cycle.random_order(rng)
            vertices = tuple(rng.sample(range(n), n))
            if (order, vertices) in seen:
                continue
            seen.add((order, vertices))
            value, _ = peak(cycle, rows, order, vertices, check_d=True)
            maximum = max(maximum, value)
            check_fibres(cycle, order, vertices, counters)
        assert len(seen) == count and maximum == 1
        print(f"C{n} exact: {count} distinct random edge/vertex orders, "
              f"{count << n} order/intersection pairs, maximum {maximum} (seed {seed})",
              flush=True)
        report_fibres(n, count, counters)


def ordinary_list(cycle, order, vertices, bx):
    anchors = []
    for edge in order[:-1]:
        u, v = cycle.edges[edge]
        pair = (1 << u) | (1 << v)
        a = pair & cycle.a
        if pair & bx and a not in anchors:
            anchors.append(a)
    for v in vertices:
        bit = 1 << v
        if bit & bx:
            break
        if bit & cycle.a and bit not in anchors:
            anchors.append(bit)
    return anchors


def check_swap(x, y, common, c, winner, pv):
    """Check the image and its inverse when a conditioned split has two C-pivots."""
    s, t = winner[x] & c, winner[y] & c
    assert s.bit_count() == t.bit_count() == 1 and common & c == s | t
    assert s & ~y and t & ~x
    new_x, new_y = x ^ s ^ t, y ^ s ^ t
    first, second = winner[new_x] & c, winner[new_y] & c
    assert (first, second) == (t, s)
    assert not (pv[new_x] & pv[new_y] & c)
    assert (new_x ^ first ^ second, new_y ^ first ^ second) == (x, y)


def check_fibres(cycle, order, vertices, counters):
    """Check the inequalities in the proof on all assignments, including all shared patterns."""
    winner, pv = cycle.tables(order, vertices)
    assert (winner, pv) == definition_tables(order, vertices)
    first, second = cycle.edges[order[0]]
    u = ((1 << first) | (1 << second)) & cycle.a
    a_rows = [[(ia | s, cycle.a ^ s) for s in submasks(cycle.a ^ ia)]
              for ia in submasks(cycle.a)]
    for bx in submasks(cycle.b):
        if not bx & cycle.boundary:
            continue  # The other orientation has an ordinary first copy.
        anchors = ordinary_list(cycle, order, vertices, bx)
        for xa in submasks(cycle.a):
            x = bx | xa
            choice = next((bit for bit in anchors if bit & xa), 0)
            assert choice == winner[x] & cycle.a
        for shared_b in submasks(bx):
            by = (cycle.b ^ bx) | shared_b
            eligible = (by << 1) | (by >> 1)
            length = next((j for j, bit in enumerate(anchors) if bit & eligible),
                          len(anchors))
            prefix = sum(anchors[:length])
            m = eligible.bit_count()
            singleton = by.bit_count() == 1 and not shared_b and not (eligible & u)
            c = eligible
            if not by:
                assert set(anchors) == set(bits(cycle.a)) and anchors[0] == u
                later = max(bits(cycle.ends), key=anchors.index)
                c = cycle.a ^ later
            for row in a_rows:
                e_sum = other_sum = later_sum = 0
                denominator = len(row)
                for xa, ya in row:
                    x, y = bx | xa, by | ya
                    common = pv[x] & pv[y] & cycle.a
                    inside, outside = common & eligible, common & ~eligible
                    assert (winner[x] & c).bit_count() <= 1 and (winner[y] & c).bit_count() <= 1
                    if (common & c).bit_count() == 2:
                        check_swap(x, y, common, c, winner, pv)
                        counters["swaps"] += 1
                    if inside:
                        assert not (xa & prefix)
                    if outside:
                        assert not (ya & eligible) and outside & ~prefix == 0
                        for bit in bits(outside):
                            assert not any(xa & pred for pred in anchors[:anchors.index(bit)])
                    e_sum += inside.bit_count()
                    other_sum += outside.bit_count()
                    if not by:
                        later_sum += bool(common & later)
                    if min(winner[x].bit_count(), winner[y].bit_count()) < 2:
                        edgeless, edged = (x, y) if winner[x].bit_count() < 2 else (y, x)
                        assert winner[edged].bit_count() == 2
                        bound = (bool(edgeless & pv[edged] & cycle.a)
                                 + (winner[edged] & ~edgeless & cycle.a).bit_count())
                        assert common.bit_count() <= bound
                total = e_sum + other_sum
                assert (e_sum << length) <= denominator
                assert (other_sum << (m + length)) <= 2 * denominator * ((1 << length) - 1)
                if by:
                    assert total <= denominator and m >= 2
                    counters["mixed"] += 1
                    if singleton:
                        assert length >= 1 and m == 2 and 4 * total <= 3 * denominator
                        counters["single"] += 1
                else:
                    assert total - later_sum <= denominator
                    assert (later_sum << anchors.index(later)) <= denominator
                    factor = 2 if u & cycle.ends else 4
                    assert factor * total <= (factor + 1) * denominator
                    counters["mono"] += 1
    neighbors = ((u << 1) | (u >> 1)) & cycle.b
    needed = 2 if u & cycle.ends else 1
    if cycle.n >= 7:
        assert (cycle.b & ~neighbors).bit_count() >= needed


def finite_lemmas(seed):
    rng = random.Random(seed)
    for n, trials in ((5, 10), (7, 24), (9, 12), (11, 3), (13, 1)):
        cycle = Cycle(n)
        counters = Counter()
        # These two orders force the first A vertex to be an endpoint and an interior vertex.
        orders = [tuple(range(n)), (1, 0, *range(2, n))]
        orders.extend(cycle.random_order(rng) for _ in range(trials))
        for order in orders:
            check_fibres(cycle, order, tuple(rng.sample(range(n), n)), counters)
        report_fibres(n, len(orders), counters)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", default="all",
                        choices=("all", "exhaustive", "sample", "lemmas"))
    parser.add_argument("--seed", type=int, default=53041645)
    args = parser.parse_args()
    if args.mode in ("all", "exhaustive"):
        exhaustive(args.seed)
    if args.mode in ("all", "sample"):
        samples(args.seed)
    if args.mode == "lemmas":
        finite_lemmas(args.seed)
    print("rc=0")
