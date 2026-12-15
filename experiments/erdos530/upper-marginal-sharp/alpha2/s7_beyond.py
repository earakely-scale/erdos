"""Exact split checks for the odd-girth theorem in S7beyond.md."""

import argparse
import itertools
import random
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so the verification assertions execute.")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from alpha2_check import edges, odd_girth, pivots, rule_from_orders
from d_check import bits, submasks


# First cover eleven cycle vertices. Adding (11, 12) completes a 13-cycle.
SPARSE_CYCLE_PREFIX = [(0, 1), (3, 4), (1, 2), (5, 6), (7, 8), (9, 10), (11, 12)]


def adjacency(n, edge_list):
    adj = [0] * n
    for a, b in edge_list:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def cycle_edges(length):
    return [(i, (i + 1) % length) for i in range(length)]


def vertices(mask):
    return (bit.bit_length() - 1 for bit in bits(mask))


def odd_cycles(adj):
    """List simple odd cycles once, starting at the least vertex."""
    cycles = []

    def extend(path, seen):
        root, last = path[0], path[-1]
        if len(path) >= 3 and len(path) % 2 and path[1] < last and adj[last] & (1 << root):
            cycles.append((tuple(path), seen))
        for v in vertices(adj[last] & ~seen):
            if v > root:
                extend(path + [v], seen | (1 << v))

    for root in range(len(adj)):
        extend([root], 1 << root)
    return sorted(cycles, key=lambda item: len(item[0]))


def distances(adj, support, start):
    distance = {start: 0}
    queue = [start]
    for v in queue:
        for w in vertices(adj[v] & support):
            if w not in distance:
                distance[w] = distance[v] + 1
                queue.append(w)
    return distance


def closed_neighbourhood(adj, support, subset):
    reached = subset
    for v in vertices(subset):
        reached |= adj[v] & support
    return reached


def bipartition(adj, support):
    """Colour the induced graph, checking every edge, and count its components."""
    parts = [0, 0]
    unseen = support
    components = 0
    while unseen:
        distances_from_root = distances(adj, support, (unseen & -unseen).bit_length() - 1)
        components += 1
        for v, d in distances_from_root.items():
            parts[d % 2] |= 1 << v
            unseen ^= 1 << v
    for part in parts:
        assert all(adj[v] & part == 0 for v in vertices(part))
    return tuple(parts), components


@dataclass(frozen=True)
class Event:
    endpoint: int  # a one-bit mask
    colour: int
    forced: int    # the vertices required exclusively in the same copy
    credit: int    # lower bound on event probability in units of 2^(-rank)
    case: str


@dataclass
class Prefix:
    support: int
    rank: int
    colours: tuple
    edges: frozenset
    first: int
    second: int
    events: tuple


def prefix_certificate(adj, cycles, order):
    """Stop before the first non-bipartite induced support and check the forest count."""
    masks = [(1 << a) | (1 << b) for a, b in order]
    support = 0
    for i, edge in enumerate(masks):
        expanded = support | edge
        witness = next((item for item in cycles if item[1] & ~expanded == 0), None)
        if witness is not None:
            break
        support = expanded
    assert witness is not None
    cycle, cycle_mask = witness
    length = len(cycle)
    assert length >= 13 and (cycle_mask & support).bit_count() >= length - 2
    # Distances are taken in the induced graph where the shortest odd cycle was found.
    for j, v in enumerate(cycle):
        measured = distances(adj, expanded, v)
        assert all(measured[w] == min(abs(j - k), length - abs(j - k))
                   for k, w in enumerate(cycle))

    colours, _ = bipartition(adj, support)
    early = frozenset(masks[:i])
    early_adj = adjacency(len(adj), order[:i])
    _, components = bipartition(early_adj, support)
    rank = support.bit_count() - components
    first, second = masks[:2]
    assert first in early and second in early
    near_second = closed_neighbourhood(adj, expanded, second)
    assert (near_second & cycle_mask).bit_count() <= 4
    events = []
    for endpoint in bits(first & ~second):
        vertex = endpoint.bit_length() - 1
        star = endpoint | early_adj[vertex]
        forced = star | second
        size = forced.bit_count()
        assert (star & cycle_mask).bit_count() <= 3
        assert first & ~forced == second & ~forced == 0
        near_endpoint = closed_neighbourhood(adj, expanded, endpoint)
        radius_two = closed_neighbourhood(adj, expanded, near_endpoint)
        assert (radius_two & cycle_mask).bit_count() <= 5
        neighbourhood = closed_neighbourhood(early_adj, support, forced)
        assert neighbourhood & ~(radius_two | near_second) == 0
        assert (cycle_mask & neighbourhood).bit_count() <= 9
        assert cycle_mask & support & ~neighbourhood
        remote = sorted(edge for edge in early if not edge & forced)
        assert remote
        if star & second:
            assert (star & second).bit_count() == 1
            assert (forced & cycle_mask).bit_count() <= 4 and rank >= size + 3
            credit, case = 4, "connected"
        else:
            assert (forced & cycle_mask).bit_count() <= 5 and rank >= size + 1
            if rank == size + 1:
                assert any((a | b | c).bit_count() == 6
                           for a, b, c in itertools.combinations(remote, 3))
                case = "three disjoint edges"
            else:
                case = "one remote edge"
            credit = 2
        colour = next(part for part in colours if endpoint & part)
        events.append(Event(endpoint, colour, forced, credit, case))
    assert len({event.colour for event in events}) == len(events)
    assert sum(event.credit for event in events) >= 4
    return Prefix(support, rank, colours, early, first, second, tuple(events))


def check_swap(colour, two, x, y, winner, pv):
    """Verify the zero image and recover both swapped vertices from its winners."""
    s, t = two & x, two & y
    assert s.bit_count() == t.bit_count() == 1 and s != t
    new_x, new_y = x ^ two, y ^ two
    assert winner[new_x] & colour == t and winner[new_y] & colour == s
    assert pv[new_x] & pv[new_y] & colour == 0


def check_split_estimates(full, both, prefix, winner, pv, has_early, stats):
    diff = full ^ both
    splits = 1 << diff.bit_count()
    hard = both & prefix.support == 0
    left, right = prefix.colours
    sum_left = sum_right = sum_outside = separated = 0
    events = prefix.events if hard else ()
    event_counts = [0] * len(events)
    for s in submasks(diff):
        x, y = both | s, full ^ s
        common = pv[x] & pv[y]
        outside = common & ~prefix.support
        assert common & ~(winner[x] | winner[y]) == 0 and common.bit_count() <= 4
        separates = not has_early[x] and not has_early[y]
        separated += separates
        assert not outside or separates
        sum_outside += outside.bit_count()
        a, b = common & left, common & right
        ca, cb = a.bit_count(), b.bit_count()
        assert ca <= 2 and cb <= 2
        if ca == 2:
            check_swap(left, a, x, y, winner, pv)
        if cb == 2:
            check_swap(right, b, x, y, winner, pv)
        sum_left += ca
        sum_right += cb
        for j, event in enumerate(events):
            w = event.forced
            if x & w == w and has_early[y]:
                z, other = x, y
            elif y & w == w and has_early[x]:
                z, other = y, x
            else:
                continue
            event_counts[j] += 1
            u = event.endpoint
            assert pv[z] == prefix.first and not pv[other] & u
            assert not common & event.colour
            # Any swap preimage must move u into z and the other winner's
            # colour vertex back into the old z. Its winner would still be e2.
            moved = winner[other] & event.colour
            if moved and moved & ~z:
                assert moved.bit_count() == 1
                old_z = (z ^ u) | moved
                assert winner[old_z] == prefix.second and not winner[old_z] & moved

    assert (separated << prefix.rank) == (splits if hard else 0)
    assert sum_outside <= 4 * separated
    assert sum_left <= splits and sum_right <= splits
    for event, count in zip(events, event_counts):
        # Once the forced set is placed, count the opposite-side edge event.
        oriented_splits = 2 * (1 << (diff & ~event.forced).bit_count())
        probability = Fraction(count, oriented_splits)
        remote_bound = Fraction(37, 64) if event.case == "three disjoint edges" else Fraction(1, 4)
        assert remote_bound <= probability <= 1
        assert count >= event.credit * separated
        colour_sum = sum_left if event.colour == left else sum_right
        assert colour_sum + count <= splits
    assert sum(event_counts) >= sum_outside
    total = sum_left + sum_right + sum_outside
    assert total <= 2 * splits, (both, total, splits)
    stats["patterns"] += 1
    stats["splits"] += splits
    stats["separated"] += separated
    stats["outside pivots"] += sum_outside
    stats["event incidences"] += sum(event_counts)
    stats["peak"] = max(stats["peak"], Fraction(total, splits))


def check_patterns(full, intersections, prefix, winner, pv, has_early, stats, order, vertex_order):
    for both in intersections:
        try:
            check_split_estimates(full, both, prefix, winner, pv, has_early, stats)
        except AssertionError as exc:
            splits = 1 << (full ^ both).bit_count()
            total = sum((pv[both | s] & pv[full ^ s]).bit_count() for s in submasks(full ^ both))
            diagnosis = "S7 counterexample" if total > 2 * splits else "Split estimate failed"
            raise AssertionError(
                f"{diagnosis}: edges={order}, vertices={list(vertex_order)}, I={list(vertices(both))}, "
                f"sum={total}, splits={splits}, average={Fraction(total, splits)}"
            ) from exc


def c5_control():
    adj = adjacency(5, cycle_edges(5))
    order = [(0, 1), (1, 2), (2, 3), (4, 0), (3, 4)]
    pv = pivots(5, rule_from_orders(adj, order, range(5)))
    total = sum((pv[s] & pv[31 ^ s]).bit_count() for s in range(32))
    assert total == 68
    print(f"C5 control: edges={order}, vertices={list(range(5))}, I=[], "
          f"sum={total}, splits=32, average={Fraction(total, 32)}")


def c11_deficits():
    """The two prescribed events need not cover the four-pivot allowance at length 11."""
    n, full = 11, (1 << 11) - 1
    adj = adjacency(n, cycle_edges(n))
    early_pairs = [(0, 1), (3, 4), (1, 2), (5, 6), (7, 8)]
    initial = early_pairs + [(9, 10)]
    order = initial + [e for e in edges(adj) if e not in initial]
    winner = rule_from_orders(adj, order, range(n))
    early = {(1 << a) | (1 << b) for a, b in early_pairs}
    early_adj = adjacency(n, early_pairs)
    forced = [(1 << u) | early_adj[u] | (1 << 3) | (1 << 4) for u in (0, 1)]
    separated, counts = 0, [0, 0]
    for x in range(full + 1):
        y = full ^ x
        separated += winner[x] not in early and winner[y] not in early
        for u, w in enumerate(forced):
            if (x & w == w and winner[y] in early) or (y & w == w and winner[x] in early):
                counts[u] += 1
    probabilities = [Fraction(count, full + 1) for count in counts]
    assert probabilities == [Fraction(7, 128), Fraction(7, 256)]
    assert Fraction(separated, full + 1) == Fraction(1, 32)
    assert sum(counts) < 4 * separated
    print("C11 prefix: unmatched events 7/128 + 7/256 = 21/256, allowance 4/32")


def subdivided_k4():
    """Check a graph with no common odd-cycle vertex, using the definition directly."""
    edge_list = []
    next_vertex = 4
    for a, b in itertools.combinations(range(4), 2):
        length = 5 if (a, b) in ((0, 1), (2, 3)) else 4
        path = [a, *range(next_vertex, next_vertex + length - 1), b]
        edge_list.extend(zip(path, path[1:]))
        next_vertex += length - 1
    n, full = next_vertex, (1 << next_vertex) - 1
    adj = adjacency(n, edge_list)
    cycles = odd_cycles(adj)
    intersection = full
    for cycle, mask in cycles:
        intersection &= mask
        assert len(cycle) == 13
    assert n == 24 and len(cycles) == 4 and not intersection

    # Use each of the four odd cycles in turn to trigger the stopping rule.
    stats = Counter()
    all_edges = edges(adj)
    for cycle, _ in cycles:
        initial = [tuple(sorted((cycle[a], cycle[b]))) for a, b in SPARSE_CYCLE_PREFIX]
        order = initial + [e for e in all_edges if e not in initial]
        prefix = prefix_certificate(adj, cycles, order)
        assert prefix.rank == 6 and prefix.support.bit_count() == 11
        structures = [(1 << a) | (1 << b) for a, b in order] + list(bits(full))
        outside = full ^ prefix.support
        extra = outside & -outside
        for both in (outside, outside ^ extra, outside | prefix.first):
            # The allowed inputs contain I, including every forced and swapped input.
            # A direct scan of ordered structures is small on these intersections.
            winner = {}
            for s in submasks(full ^ both):
                x = both | s
                winner[x] = next((w for w in structures if w & x == w), 0)
            pv = {x: sum(b for b in bits(full) if winner[x | b] & b) for x in winner}
            has_early = {x: w in prefix.edges for x, w in winner.items()}
            check_patterns(full, (both,), prefix, winner, pv, has_early, stats, order, range(n))
    print(f"Subdivided K4: 4 odd cycles of length 13, empty common intersection; "
          f"{stats['patterns']} prescribed patterns, {stats['splits']} splits, "
          f"peak={stats['peak']}")


def survey(name, length, attachments, rules, patterns, rng):
    n = max(v for edge in attachments for v in edge) + 1
    adj = adjacency(n, cycle_edges(length) + attachments)
    all_edges = edges(adj)
    cycles = odd_cycles(adj)
    assert len(cycles[0][0]) == odd_girth(adj) == length
    # The first six edges cover eleven cycle vertices, with three disjoint
    # remote edges for endpoint 1. On C13 the seventh edge completes the cycle.
    planted = SPARSE_CYCLE_PREFIX + [e for e in all_edges if e not in SPARSE_CYCLE_PREFIX]
    full = (1 << n) - 1
    stats = Counter()
    branches = Counter()
    for j in range(rules + 1):
        order = rng.sample(all_edges, len(all_edges)) if j else planted
        vertex_order = rng.sample(range(n), n)
        prefix = prefix_certificate(adj, cycles, order)
        branches.update(event.case for event in prefix.events)
        stats["cyclic prefixes"] += len(prefix.edges) > prefix.rank
        winner = rule_from_orders(adj, order, vertex_order)
        pv = pivots(n, winner)
        has_early = [w in prefix.edges for w in winner]
        if n <= 11:
            intersections = range(full + 1)
        else:
            intersections = set(rng.sample(range(full + 1), patterns))
            intersections.update((0, full, full ^ prefix.support))
        check_patterns(full, intersections, prefix, winner, pv, has_early, stats, order, vertex_order)
    if length == 13:
        assert branches["three disjoint edges"] > 0
    assert stats["peak"] == 2 and stats["separated"] > 0
    print(f"{name} (n={n}, odd girth={length}): {rules} random rules + 1 prescribed")
    print("  " + ", ".join(f"{k}={stats[k]}" for k in (
        "patterns", "splits", "separated", "outside pivots", "event incidences", "peak")))
    print("  " + ", ".join(f"{k}={branches[k]}" for k in (
        "connected", "one remote edge", "three disjoint edges"))
        + f", cyclic prefixes={stats['cyclic prefixes']}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", type=int, default=100, help="random priority rules per graph")
    parser.add_argument("--patterns", type=int, default=200, help="distinct random intersections per rule")
    parser.add_argument("--seed", type=int, default=5301311)
    args = parser.parse_args()
    if args.rules < 1 or not 1 <= args.patterns <= 1 << 14:
        parser.error("require positive --rules and 1 <= --patterns <= 16384")
    rng = random.Random(args.seed)
    print(f"seed={args.seed}, random intersections per rule={args.patterns}")
    c5_control()
    c11_deficits()
    subdivided_k4()
    fixtures = [
        ("C13 with a leaf", 13, [(0, 13)]),
        ("C13 with three leaves at one vertex", 13, [(0, 13), (0, 14), (0, 15)]),
        ("C13 with a second path of length two from 0 to 2", 13, [(0, 13), (13, 2)]),
        ("C13 with two doubled vertices", 13, [(0, 13), (13, 2), (5, 14), (14, 7)]),
        ("C15 with a second path of length three from 0 to 1", 15, [(0, 15), (15, 16), (16, 1)]),
    ]
    for name, length, attachments in fixtures:
        survey(name, length, attachments, args.rules, args.patterns, rng)
    print("All checks passed.")


if __name__ == "__main__":
    main()
