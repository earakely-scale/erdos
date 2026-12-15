"""Exact prefix certificates and full-split checks for S7girth11.md."""

import argparse
import itertools
import random
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import factorial
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so the verification assertions execute.")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from s7_beyond import (
    adjacency, bipartition, c5_control, c11_deficits, check_swap, cycle_edges,
    distances, edges, odd_cycles, odd_girth, pivots, rule_from_orders, submasks, vertices,
)


def edge_mask(pair):
    a, b = pair
    return (1 << a) | (1 << b)


def prefix_winners(order, support):
    """A zero means that the continuation of the edge list can still decide."""
    return {x: next((e for e in order if x & e == e), 0) for x in submasks(support)}


def certified_zeros(x, y, wx, wy, colours, win):
    """Bits for colour classes whose inverse swap fails already on the prefix."""
    certified = 0
    for j, colour in enumerate(colours):
        s, t = wx & colour, wy & colour
        if win[y | s] & s or win[x | t] & t:
            continue
        pair = s | t
        old_x, old_y = win[x ^ pair], win[y ^ pair]
        if (old_x and not old_x & t) or (old_y and not old_y & s):
            certified |= 1 << j
    return certified


def check_event_counts(events, certified, support, separated, orientations=1):
    counts = [0] * len(events)
    for x, zeros in certified.items():
        used = 0
        for j, event in enumerate(events):
            if event.occurs(x, support ^ x):
                assert zeros & event.colour_bit and not used & event.colour_bit
                used |= event.colour_bit
                counts[j] += orientations
    assignments = 1 << support.bit_count()
    for count, event in zip(counts, events):
        assert Fraction(count, assignments) == event.probability
    assert sum(counts) >= 2 * separated


def nine_cycle_extension(names, n, pairs):
    """Realize the prefix on a nine-cycle with its last one or two vertices missing."""
    if names[0] == "S4":
        path = [1, 0, 2, 4, 5, 6, 7]  # Vertex 3 is a leaf at 0.
    elif names[0] == "C4":
        path = [0, 1, 2, 4, 5, 6, 7]  # Vertex 3 is another common neighbour of 0 and 2.
    else:
        path = list(range(7 if n % 2 else 8))
    circuit = path + list(range(n, n + 9 - len(path)))
    graph = pairs + list(zip(circuit, circuit[1:] + circuit[:1]))
    adj = adjacency(max(circuit) + 1, graph)
    assert odd_girth(adj) == 9
    bipartition(adj, (1 << n) - 1)
    return sum(1 << i for i in path)


def small_prefixes():
    edge = [(0, 1)]
    p3 = edge + [(1, 2)]
    p4 = p3 + [(2, 3)]
    components = {
        "E": edge, "P3": p3, "P4": p4, "P5": p4 + [(3, 4)],
        "S4": edge + [(0, 2), (0, 3)], "C4": p4 + [(3, 0)],
    }
    # Minimum total colour incidences over all orders and proper two-colourings.
    cases = [
        (("P3", "E", "E"), 32),
        (("E",) * 4, 124),
        (("P5", "E"), 14),
        (("P4", "P3"), 16),
        (("P4", "E", "E"), 52),
        (("S4", "E", "E"), 80),
        (("C4", "E", "E"), 52),
        (("P3", "P3", "E"), 86),
        (("P3", "E", "E", "E"), 248),
        (("E",) * 5, 820),
    ]
    for names, expected in cases:
        n, masks, parts = 0, [], []
        for name in names:
            component = components[name]
            size = 1 + max(v for pair in component for v in pair)
            colours, count = bipartition(adjacency(size, component), (1 << size) - 1)
            assert count == 1
            parts.append(tuple(colour << n for colour in colours))
            masks.extend(edge_mask(pair) << n for pair in component)
            n += size
        full = (1 << n) - 1
        rank, sep = n - len(parts), 1 << len(parts)
        edge_pairs = [tuple(vertices(e)) for e in masks]
        early_adj = adjacency(n, edge_pairs)
        cycle_on_support = nine_cycle_extension(names, n, edge_pairs)
        colourings = [sum(p) for p in itertools.product(*parts) if p[0] == parts[0][0]]
        least, orders = None, 0
        for order in itertools.permutations(masks):
            orders += 1
            win = prefix_winners(order, full)
            # Count both orientations once the winning edges of both copies are fixed.
            pairs = [(x, full ^ x, win[x], win[full ^ x])
                     for x in range(1 << (n - 1)) if win[x] and win[full ^ x]]
            for a in colourings:
                colours = (a, full ^ a)
                certified = {x: certified_zeros(x, y, wx, wy, colours, win) for x, y, wx, wy in pairs}
                total = 2 * sum(z.bit_count() for z in certified.values())
                least = total if least is None else min(least, total)
                _, events = paper_events(order, early_adj, full, cycle_on_support, 9, rank, colours)
                check_event_counts(events, certified, full, sep, orientations=2)
        assert least == expected and least >= 2 * sep
        print(f"{'+'.join(names):13} n={n} r={n-len(parts)} orders={orders} "
              f"colourings={len(colourings)} min={least} separated={sep}")


@dataclass
class Event:
    """One colour's zero, with a forced side and alternatives for the opposite side."""

    colour_bit: int
    probability: Fraction
    same: int
    other: tuple
    monochrome: tuple = ()
    crossing: tuple = ()

    def occurs(self, x, y):
        if y & self.same == self.same:
            x, y = y, x
        return (x & self.same == self.same and any(y & e == e for e in self.other)
                and all(x & e == e or y & e == e for e in self.monochrome)
                and all(x & e and y & e for e in self.crossing))


def star_event(endpoint, blocker, order, adj, support, colours):
    assert blocker == next(e for e in order if not e & endpoint)
    forced = endpoint | adj[endpoint.bit_length() - 1] | blocker
    remote = tuple(e for e in order if not e & forced)
    assert remote
    free = support ^ forced
    good = sum(any(x & e == e for e in remote) for x in submasks(free))
    probability = Fraction(2 * good, 1 << support.bit_count())
    assert probability >= Fraction(1, 1 << (forced.bit_count() + 1))
    return Event(1 << next(i for i, c in enumerate(colours) if c & endpoint),
                 probability, forced, remote)


def opposite_events(order, rank, colours):
    first, second, third = order[:3]
    fixed = third & (first | second)
    j = next(i for i, c in enumerate(colours) if not c & fixed)
    event = Event(1 << j, Fraction(1, 16), first, (second,), (third,))
    if rank >= 5:
        return "opposite edges", [event]
    assert rank == 4
    if not fixed:
        return "three disjoint edges", [event, Event(1 << (1 - j), Fraction(1, 16),
                                                    first, (second,), (third,))]
    fourth = order[3]
    assert len(order) == 4 and not fourth & (first | second | third)
    return "fourth edge", [
        event,
        Event(1 << j, Fraction(1, 32), first, (second,), (fourth,), (third,)),
        Event(1 << (1 - j), Fraction(1, 32), first, (second,), (third, fourth)),
    ]


def paper_events(order, early_adj, support, cycle, length, rank, colours):
    """Select the paper events and check the cycle and forest estimates on this prefix."""
    first, second, third = order[:3]
    if not first & second and (third & (first | second)).bit_count() <= 1:
        return opposite_events(order, rank, colours)

    # The shared endpoint of e1 and e2, or the bridge e3, supplies this neighbour.
    u = first & ~second if first & second else first & third
    assert u.bit_count() == 1 and early_adj[u.bit_length() - 1] & second
    v = first ^ u
    neighbours = early_adj[u.bit_length() - 1]
    w = second & ~neighbours
    assert w.bit_count() == 1
    forced = u | neighbours | w
    size = forced.bit_count()
    closed = forced
    for i in vertices(forced):
        closed |= early_adj[i]
    assert (cycle & forced).bit_count() <= 4 and (cycle & closed).bit_count() <= 6
    assert cycle & support & ~closed
    assert 2 * (rank - (size - 1)) >= (cycle & support & ~forced).bit_count()
    event = star_event(u, second, order, early_adj, support, colours)
    if rank >= size + 2:
        return "one star", [event]

    assert length == 9 and rank == size + 1
    assert (support & ~forced).bit_count() >= 3
    component = sum(1 << i for i in distances(early_adj, support, u.bit_length() - 1))
    assert any(not e & component for e in order)
    neighbours_v = early_adj[v.bit_length() - 1]
    assert (cycle & (neighbours | neighbours_v)).bit_count() <= 4
    assert rank >= neighbours.bit_count() + neighbours_v.bit_count() + 1
    assert neighbours_v.bit_count() <= 2
    blocker = next(e for e in order if not e & v)
    if rank == 4:
        assert first & second and len(order) == 4
        second_event = star_event(v, blocker, order, early_adj, support, colours)
        assert (event.probability, second_event.probability) == (Fraction(7, 64), Fraction(1, 64))
        return "P3 and two edges", [event, second_event]
    if second & v and not blocker & (first | second):
        assert (first | second).bit_count() == 3 and all(e & v for e in order[:order.index(blocker)])
        return "first remote edge", [Event(event.colour_bit, Fraction(1, 16), first | second, (blocker,))]
    assert blocker & component
    second_event = star_event(v, blocker, order, early_adj, support, colours)
    if rank >= 6 or second_event.same.bit_count() <= 4 or len(event.other) >= 2:
        return "two stars", [event, second_event]
    # In the P5 + E case the path is a-v-u-b-d, first vu, second bd.
    assert rank == 5 and support.bit_count() == 7 and not first & second
    a = neighbours_v & ~u
    assert a.bit_count() == 1 and len(event.other) == 1
    remote, = event.other
    assert set(order) == {a | v, first, third, second, remote} and third & u and third & second
    extra = Event(event.colour_bit, Fraction(1, 64), first | remote, (second | a,))
    return "P5 and one edge", [event, second_event, extra]


@dataclass
class Prefix:
    support: int
    rank: int
    colours: tuple
    edges: frozenset
    certified: dict
    branch: str


def make_prefix(adj, cycles, order):
    masks = [edge_mask(e) for e in order]
    support = 0
    for i, e in enumerate(masks):
        expanded = support | e
        witness = next((item for item in cycles if item[1] & ~expanded == 0), None)
        if witness is not None:
            break
        support = expanded
    assert witness is not None
    circuit, cycle = witness
    length = len(circuit)
    assert length >= 9 and (cycle & support).bit_count() >= length - 2
    colours, _ = bipartition(adj, support)
    early = masks[:i]
    early_adj = adjacency(len(adj), order[:i])
    _, components = bipartition(early_adj, support)
    rank = support.bit_count() - components
    branch, events = paper_events(early, early_adj, support, cycle, length, rank, colours)
    win = prefix_winners(early, support)
    certified = {}
    for x, wx in win.items():
        y = support ^ x
        wy = win[y]
        certified[x] = certified_zeros(x, y, wx, wy, colours, win) if wx and wy else 0
    sep = sum(not wx and not win[support ^ x] for x, wx in win.items())
    assert sep == 1 << components
    check_event_counts(events, certified, support, sep)
    assert sum(z.bit_count() for z in certified.values()) >= 2 * sep
    return Prefix(support, rank, colours, frozenset(early), certified, branch)


def check_patterns(n, intersections, prefix, winner, pv, stats):
    full = (1 << n) - 1
    early = [w in prefix.edges for w in winner]
    for both in intersections:
        splits = 1 << (full ^ both).bit_count()
        separated = inside = outside = zero_sep = credits = unmatched = 0
        for s in submasks(full ^ both):
            x, y = both | s, full ^ s
            common = pv[x] & pv[y]
            selected = winner[x] | winner[y]
            assert not common & ~selected and common.bit_count() <= 4
            sep = not early[x] and not early[y]
            out = (common & ~prefix.support).bit_count()
            certified = 0 if both & prefix.support else prefix.certified[x & prefix.support]
            if sep:
                assert not both & prefix.support
                assert common & prefix.support == selected & prefix.support
            else:
                assert out == 0
            zeros = 0
            for j, colour in enumerate(prefix.colours):
                k = common & colour
                if k.bit_count() == 2:
                    check_swap(colour, k, x, y, winner, pv)
                elif not k:
                    # The two current winners give the only possible inverse exchange.
                    a, b = winner[x] & colour, winner[y] & colour
                    if a and b and not (a & y or b & x):
                        pair = a | b
                        if pv[x ^ pair] & pv[y ^ pair] & colour == pair:
                            continue
                    zeros |= 1 << j
                else:
                    assert k.bit_count() == 1
            assert not certified & ~zeros
            if sep:
                absent = sum(1 << j for j, colour in enumerate(prefix.colours) if not selected & colour)
                assert zeros == absent
                assert out <= 2 + zeros.bit_count()
                zero_sep += zeros.bit_count()
            separated += sep
            credits += certified.bit_count()
            unmatched += zeros.bit_count()
            inside += (common & prefix.support).bit_count()
            outside += out
        assert inside + unmatched == 2 * splits
        assert separated << prefix.rank == (0 if both & prefix.support else splits)
        assert outside <= 2 * separated + zero_sep
        assert 2 * separated <= credits <= unmatched - zero_sep
        assert inside + outside <= 2 * splits
        stats["patterns"] += 1
        stats["splits"] += splits
        stats["separated"] += separated
        stats["outside"] += outside
        stats["zeros on separation"] += zero_sep
        stats["peak"] = max(stats["peak"], Fraction(inside + outside, splits))


def prescribed_c11():
    c11_deficits()
    adj = adjacency(11, cycle_edges(11))
    start = [(0, 1), (3, 4), (1, 2), (5, 6), (7, 8), (9, 10)]
    order = start + [e for e in edges(adj) if e not in start]
    prefix = make_prefix(adj, odd_cycles(adj), order)
    winner = rule_from_orders(adj, order, range(11))
    stats = Counter()
    pv = pivots(11, winner)
    check_patterns(11, [0], prefix, winner, pv, stats)
    assert prefix.branch == "opposite edges" and prefix.rank == 5
    assert stats["separated"] == 64
    assert Fraction(2 * stats["separated"], stats["splits"]) == Fraction(1, 16)
    print(f"C11 prescribed: {stats['splits']} splits, separated={stats['separated']}, "
          f"outside={stats['outside']}, zeros on separation={stats['zeros on separation']}, "
          f"new allowance=1/16, opposite-edge event=1/16, average={stats['peak']}")
    check_patterns(11, range(1, 1 << 11), prefix, winner, pv, stats)
    assert stats["patterns"] == 1 << 11 and stats["splits"] == 3 ** 11 and stats["peak"] == 2
    print(f"C11 prescribed, all intersections: {stats['patterns']} patterns, "
          f"{stats['splits']} splits, peak={stats['peak']}")
    patterns, splits = stats["patterns"], stats["splits"]
    for support in range((1 << 11) - 1):
        bipartition(adj, support)  # Every proper induced subgraph is a linear forest.
        for both in submasks(support):
            diff = support ^ both
            count = 1 << diff.bit_count()
            score = sum((pv[both | s] & pv[support ^ s] & support).bit_count() for s in submasks(diff))
            assert score <= 2 * count
            patterns += 1
            splits += count
    assert patterns == 3 ** 11 and splits == 4 ** 11
    print(f"C11 prescribed, all supports: {patterns} patterns, {splits} splits, peak=2")


def prescribed_c9():
    adj = adjacency(10, cycle_edges(9) + [(1, 9)])
    cycles = odd_cycles(adj)
    # The connected star covers 0,1,2,3,9. The path 4,5,6 is another component.
    for branch, middle in [
        ("two stars", [(0, 1), (1, 9), (4, 5)]),
        ("first remote edge", [(4, 5), (0, 1), (1, 9)]),
    ]:
        start = [(1, 2), (2, 3)] + middle + [(5, 6), (7, 8)]
        order = start + [e for e in edges(adj) if e not in start]
        prefix = make_prefix(adj, cycles, order)
        assert prefix.branch == branch and prefix.rank == 6
        winner = rule_from_orders(adj, order, range(10))
        stats = Counter()
        check_patterns(10, range(1 << 10), prefix, winner, pivots(10, winner), stats)
        assert stats["splits"] == 3 ** 10 and stats["peak"] == 2
        print(f"C9 with a leaf, prescribed {branch}: {stats['patterns']} patterns, "
              f"{stats['splits']} splits, peak={stats['peak']}")
    adj = adjacency(9, cycle_edges(9))
    cycles = odd_cycles(adj)
    for branch, early in [
        ("three disjoint edges", [(0, 1), (3, 4), (5, 6), (1, 2)]),
        ("fourth edge", [(0, 1), (3, 4), (1, 2), (5, 6)]),
        ("P3 and two edges", [(0, 1), (1, 2), (3, 4), (5, 6)]),
        ("P5 and one edge", [(1, 2), (3, 4), (2, 3), (0, 1), (5, 6)]),
    ]:
        start = early + [(7, 8)]
        order = start + [e for e in edges(adj) if e not in start]
        prefix = make_prefix(adj, cycles, order)
        assert prefix.branch == branch
        winner = rule_from_orders(adj, order, range(9))
        stats = Counter()
        check_patterns(9, range(1 << 9), prefix, winner, pivots(9, winner), stats)
        assert stats["splits"] == 3 ** 9 and stats["peak"] == 2
        print(f"C9, prescribed {branch}: {stats['patterns']} patterns, "
              f"{stats['splits']} splits, peak={stats['peak']}")


def survey(name, length, graph, rules, patterns, rng):
    n = 1 + max(v for e in graph for v in e)
    adj = adjacency(n, graph)
    cycles = odd_cycles(adj)
    assert len(cycles[0][0]) == odd_girth(adj) == length
    edge_list = edges(adj)
    if rules > factorial(len(edge_list)):
        raise ValueError(f"{name} has only {factorial(len(edge_list))} edge orders")
    seen = set()
    stats, branches = Counter(), Counter()
    while len(seen) < rules:
        order = tuple(rng.sample(edge_list, len(edge_list)))
        if order in seen:
            continue
        seen.add(order)
        prefix = make_prefix(adj, cycles, order)
        branches[prefix.branch] += 1
        winner = rule_from_orders(adj, order, rng.sample(range(n), n))
        pv = pivots(n, winner)
        full = (1 << n) - 1
        intersections = set(rng.sample(range(1 << n), patterns))
        # Each order also gets a hard intersection, the unrestricted split, and equality.
        intersections.update((0, full ^ prefix.support, full))
        check_patterns(n, sorted(intersections), prefix, winner, pv, stats)
    assert stats["peak"] == 2 and stats["separated"] > 0
    print(f"{name} (n={n}, odd girth={length}), {rules} random orders: {dict(sorted(branches.items()))}")
    print("  " + ", ".join(f"{key}={stats[key]}" for key in
          ("patterns", "splits", "separated", "outside", "zeros on separation", "peak")), flush=True)


def subdivided_k4():
    graph = []
    for i, (u, v) in enumerate(itertools.combinations(range(4), 2)):
        a = 4 + 2 * i
        graph.extend(((u, a), (a, a + 1), (a + 1, v)))
    cycles = odd_cycles(adjacency(16, graph))
    assert len(cycles) == 4
    common = (1 << 16) - 1
    for cycle, mask in cycles:
        assert len(cycle) == 9
        common &= mask
    assert common == 0
    return graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", type=int, default=100, help="distinct random edge orders per graph")
    parser.add_argument("--patterns", type=int, default=200, help="distinct random intersections per order")
    parser.add_argument("--seed", type=int, default=5301109)
    parser.add_argument("--finite-only", action="store_true", help="only reproduce the exhaustive table")
    args = parser.parse_args()
    if args.rules < 1 or not 1 <= args.patterns <= 1 << 10:
        parser.error("require a positive number of orders and 1..1024 intersections per order")
    small_prefixes()
    if args.finite_only:
        return
    rng = random.Random(args.seed)
    print(f"seed={args.seed}, random intersections per order={args.patterns}")
    c5_control()
    prescribed_c11()
    prescribed_c9()
    fixtures = [
        ("C11 with a leaf", 11, cycle_edges(11) + [(0, 11)]),
        ("C11 with a second three-edge path from 0 to 3", 11,
         cycle_edges(11) + [(0, 11), (11, 12), (12, 3)]),
        ("C11 with two doubled vertices and a leaf", 11,
         cycle_edges(11) + [(0, 11), (11, 2), (4, 12), (12, 6), (0, 13)]),
        ("C9 with a doubled vertex", 9, cycle_edges(9) + [(0, 9), (9, 2)]),
        ("K4 with every edge subdivided into three edges", 9, subdivided_k4()),
    ]
    for name, length, graph in fixtures:
        survey(name, length, graph, args.rules, args.patterns, rng)
    print("All checks passed.")


if __name__ == "__main__":
    main()
