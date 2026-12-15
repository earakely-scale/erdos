"""Classify nine-vertex stopping graphs of odd girth seven and check their S7 prefixes."""

import argparse
import bisect
import itertools
import math
import random
import sys
import time
from collections import Counter
from dataclasses import dataclass
from functools import reduce
from operator import or_
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so the checks execute.")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from s7_beyond import adjacency, bits, cycle_edges, odd_cycles, odd_girth, pivots
from s7_beyond import rule_from_orders, submasks
from s7_graphs import graph6, graphs_by_size
from s7_prefix_extension import Extension, PrefixSearch, best_tail, best_tail_by_loss, mask_of


def marked_attachments(adj):
    """All markings of a C7 and the two ordered vertices off it."""
    for cycle, _ in odd_cycles(adj):
        if len(cycle) != 7:
            continue
        a, b = sorted(set(range(9)) - set(cycle))
        for start in range(7):
            for direction in (1, -1):
                order = [cycle[(start + direction * i) % 7] for i in range(7)]
                left, right = (sum(((adj[v] >> u) & 1) << i for i, u in enumerate(order))
                               for v in (a, b))
                link = (adj[a] >> b) & 1
                yield left, right, link
                yield right, left, link


def cycle_key(adj):
    return min(marked_attachments(adj))


def can_stop(adj, pairs, cycles):
    # An earlier bipartite endpoint set must be covered by old edges.
    # Conversely, listing all its internal edges realizes such a prefix.
    full = (1 << len(adj)) - 1
    for edge in map(mask_of, pairs):
        for added in (edge, *bits(edge)):
            old = full ^ added
            if all(c & added for c in cycles) and all(
                    row & old for v, row in enumerate(adj) if old >> v & 1):
                return True
    return False


def attachment_recount():
    """Try every pair of neighbourhoods and the optional edge off a fixed chordless C7."""
    base = cycle_edges(7)
    keys = set()
    for a, b, link in itertools.product(range(128), range(128), range(2)):
        # Two neighbours on C7 at distance 1 or 3 give a triangle or a 5-cycle.
        if any(m & ((m << d) | (m >> (7 - d))) for m in (a, b) for d in (1, 3)):
            continue
        extra = [(u, v) for v, m in ((7, a), (8, b)) for u in range(7) if m >> u & 1]
        pairs = base + extra + ([(7, 8)] if link else [])
        adj = adjacency(9, pairs)
        cycles = [mask for _, mask in odd_cycles(adj)]
        if min(c.bit_count() for c in cycles) == 7 and can_stop(adj, pairs, cycles):
            keys.add(cycle_key(adj))
    return keys


@dataclass
class Inventory:
    search: PrefixSearch
    orders: int
    prefixes: int
    patterns: int
    choices: list
    cumulative: list

    def sample(self, rng):
        """Uniform prefix orbit, with replacement, without visiting preceding orbits."""
        j = bisect.bisect_right(self.cumulative, rng.randrange(self.cumulative[-1]))
        old, last, added = self.choices[j]
        order = [bit.bit_length() - 1 for bit in bits(old)]
        rng.shuffle(order)
        return (*order, last), added


def inventory(adj):
    search = PrefixSearch(adj)
    m = len(search.pairs)
    supports = [0] * (1 << m)
    fixed_edges = [sum(1 << j for j in range(m) if perm[j] == j) for perm in search.actions]
    fixed_prefixes = fixed_patterns = orders = 0
    choices, cumulative = [], []
    for old in range(1 << m):
        if old:
            bit = old & -old
            supports[old] = supports[old ^ bit] | search.edge_masks[bit.bit_length() - 1]
        support = supports[old]
        if search.nonbip[support]:
            continue
        for last, edge in enumerate(search.edge_masks):
            if support | edge != search.full:
                continue
            added = search.full ^ support
            used = old | (1 << last)
            arrangements = math.factorial(old.bit_count())
            stabilizer = sum(used & ~fixed == 0 for fixed in fixed_edges)
            weight = arrangements * stabilizer
            fixed_prefixes += weight
            fixed_patterns += weight << added.bit_count()
            orders += arrangements * math.factorial(m - used.bit_count())
            choices.append((old, last, added))
            cumulative.append(fixed_prefixes)
    group = len(search.actions)
    assert fixed_prefixes % group == fixed_patterns % group == 0
    return Inventory(search, orders, fixed_prefixes // group, fixed_patterns // group,
                     choices, cumulative)


def catalogue():
    entries = [inventory(adj) for adj in graphs_by_size(9)[9] if odd_girth(adj) == 7]
    return sorted((entry for entry in entries if entry.prefixes), key=lambda e: e.prefixes)


class PackedTable:
    """Bit x, for 0 ≤ x < 2^n, represents the split with first copy x."""

    def __init__(self, search):
        self.search = search
        full = search.full
        self.contains = [sum(1 << (m | s) for s in submasks(full ^ m)) for m in range(full + 1)]
        self.edge_in = [self.contains[m] for m in search.edge_masks]
        self.edge_out = [sum(1 << s for s in submasks(full ^ m)) for m in search.edge_masks]
        self.vertex_bits = list(bits(full))

    def bounds(self, order, added):
        search = self.search
        n = len(search.adj)
        # The second arrays use the reversed input full ^ x.
        won, reversed_won = [0] * n, [0] * n
        active = reversed_active = 0
        for j in order:
            u, v = search.pairs[j]
            first = self.edge_in[j] & ~active
            reverse_first = self.edge_out[j] & ~reversed_active
            won[u] |= first
            won[v] |= first
            reversed_won[u] |= reverse_first
            reversed_won[v] |= reverse_first
            active |= first
            reversed_active |= reverse_first
        absent_pivot = [w >> b for w, b in zip(won, self.vertex_bits)]
        pivot = [w | p for w, p in zip(won, absent_pivot)]
        reverse_pivot = [w | (w << b) for w, b in zip(reversed_won, self.vertex_bits)]

        for i in submasks(added):
            valid = self.contains[i]
            # On valid x the other input is full ^ (x - i), with no borrow.
            other = reversed_active << i
            both = valid & active & other
            mixed = valid & active & ~other
            neither = (valid & ~(active | other)).bit_count()
            fixed = sum((both & p & (rp << i)).bit_count() for p, rp in zip(pivot, reverse_pivot))
            # In an active copy the winning edge has two endpoints. Its shared
            # endpoints must be removed from |w(x) minus y| in the mixed row.
            exclusive = 2 * mixed.bit_count()
            present = absent_pivot.copy()
            for b in bits(i):
                v = b.bit_length() - 1
                exclusive -= (mixed & won[v]).bit_count()
                present[v] = pivot[v]
            meets = reduce(or_, present, 0)
            contains_edge = reduce(or_, (present[u] & present[v] for u, v in search.pairs), 0)
            mixed_sum = exclusive + (mixed & meets).bit_count() + (mixed & contains_edge).bit_count()
            yield i, fixed + 4 * neither + 2 * mixed_sum


def checked_tail(candidates, weights):
    optimum = best_tail_by_loss(candidates, weights)
    assert optimum == best_tail(candidates, weights)
    return optimum


def evaluate(search, order, added, packed=None, crosscheck=False):
    extension = None
    refined = 0
    failures = []
    if packed:
        tables = packed.bounds(order, added)
        solver = checked_tail if crosscheck else best_tail_by_loss
    else:
        tables = ((i, None) for i in submasks(added))
        solver = best_tail
    for shared, coarse in tables:
        den = 1 << (search.full ^ shared).bit_count()
        if coarse is None or crosscheck or coarse > 2 * den:
            if extension is None:
                extension = Extension(search.adj, [search.pairs[j] for j in order],
                                      search.full, search.has_edge)
            if crosscheck:
                assert coarse == extension.bound(shared, table_only=True)[0]
            num, _, used = extension.bound(shared, tail_solver=solver)
            if coarse is not None:
                assert used == (coarse > 2 * den)
        else:
            num, used = coarse, False
        if num > 2 * den:
            failures.append((shared, num))
        refined += used
    return refined, failures


def continuation(search, order, shared):
    """Sum the actual pivots for a concrete tail, with empty exterior."""
    complete = [search.pairs[j] for j in order]
    complete.extend(e for j, e in enumerate(search.pairs) if j not in order)
    winners = rule_from_orders(search.adj, complete, range(len(search.adj)))
    pv = pivots(len(search.adj), winners)
    return sum((pv[shared | s] & pv[search.full ^ s]).bit_count()
               for s in submasks(search.full ^ shared))


def controls(entries, samples):
    # The first four edges of S7.md's C5 example reach the whole cycle.
    c5 = PrefixSearch(adjacency(5, cycle_edges(5)))
    order = tuple(c5.pairs.index(e) for e in [(0, 1), (1, 2), (2, 3), (0, 4)])
    used, excess = evaluate(c5, order, 1 << 4, PackedTable(c5), True)
    assert used == 2 and dict(excess) == {0: 70, 1 << 4: 34}
    assert [continuation(c5, order, i) for i in (0, 1 << 4)] == [68, 34]
    print("On C5 the empty intersection gives bound 70/32 and direct sum 68/32. "
          "Sharing vertex 4 gives 34/16 for both.")

    # A directed cycle of strict preferences forces a positive loss.
    assert checked_tail([1, 2, 4], {3: {1: 1}, 6: {2: 1}, 5: {4: 1}}) == 2
    rng = random.Random(5307900)
    for _ in range(32):
        candidates = [1, 2, 4, 8, *rng.sample([3, 5, 6, 9, 10, 12], 2)]
        weights = {s: {v: rng.randrange(5) for v in bits(s)} for s in range(1, 16)}
        def reward(tail):
            total = 0
            for s, counts in weights.items():
                winner = next(c for c in tail if c & s == c)
                total += sum(counts[v] for v in bits(winner))
            return total
        assert checked_tail(candidates, weights) == max(map(reward, itertools.permutations(candidates)))
    print("Both projected-tail solvers satisfy 2 of 3 cyclic preferences and match the "
          "optimum over all 6! permutations on each of 32 further inputs.")

    pairs = refined = 0
    for j, entry in enumerate(entries, 1):
        rng = random.Random(5307900 + j)
        packed = PackedTable(entry.search)
        for _ in range(samples):
            order, added = entry.sample(rng)
            used, failures = evaluate(entry.search, order, added, packed, True)
            assert not failures, (j, order, failures)
            pairs += 1 << added.bit_count()
            refined += used
    print(f"Packed and scalar agree on {len(entries) * samples} sampled prefixes, "
          f"{pairs} intersection numerators and {refined} exact tail optima.")


def run(entry, packed):
    search = entry.search
    stats = Counter()
    start = time.process_time()
    for order, added, orbit in search.orbits():
        refined, failures = evaluate(search, order, added, packed)
        for i, num in failures:
            den = 1 << (search.full ^ i).bit_count()
            actual = continuation(search, order, i)
            assert actual <= num
            if not stats["failed"] or (actual > 2 * den and not stats["violations"]):
                print(f"   witness prefix={order} i={i} bound={num}/{den} "
                      f"direct continuation={actual}/{den}", flush=True)
            stats["failed"] += 1
            stats["violations"] += actual > 2 * den
        stats["prefixes"] += 1
        stats["orders"] += orbit * math.factorial(len(search.pairs) - len(order))
        stats["pairs"] += 1 << added.bit_count()
        stats["refined"] += refined
    assert (stats["orders"], stats["prefixes"], stats["pairs"]) == (
        entry.orders, entry.prefixes, entry.patterns)
    elapsed = time.process_time() - start
    print(f"   exhausted={entry.prefixes} refined={stats['refined']} failed={stats['failed']} "
          f"direct_violations={stats['violations']} "
          f"CPU_s={elapsed:.3f} ms/orbit={1000 * elapsed / entry.prefixes:.4f}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("census", "controls", "pilot", "check"))
    parser.add_argument("--samples", type=int, default=200)
    parser.add_argument("--types", type=int, nargs="+", help="indices from the census")
    parser.add_argument("--scalar", action="store_true", help="use the reference split loop")
    parser.add_argument("--crosscheck", action="store_true", help="check pilot numerators against scalar sums")
    args = parser.parse_args()
    if args.samples <= 0:
        parser.error("--samples must be positive")
    if args.crosscheck and (args.scalar or args.mode != "pilot"):
        parser.error("--crosscheck requires a packed pilot")
    entries = catalogue()
    if args.mode == "controls":
        controls(entries, args.samples)
        return
    if args.types and any(not 1 <= j <= len(entries) for j in args.types):
        parser.error("unknown census index")
    if args.mode == "census":
        keys = []
        for entry in entries:
            markings = list(marked_attachments(entry.search.adj))
            key = min(markings)
            assert markings.count(key) == len(entry.search.actions)
            keys.append(key)
        assert len(set(keys)) == len(keys) and set(keys) == attachment_recount()
        print(f"{len(entries)} stopping types. Attachment recount and all automorphism orders agree.")
    for j, entry in enumerate(entries, 1):
        if args.types and j not in args.types:
            continue
        search = entry.search
        print(f"{j:2d} {graph6(search.adj)} attachments={cycle_key(search.adj)} "
              f"edges={len(search.pairs)} aut={len(search.actions)} "
              f"labelled={entry.orders} orbits={entry.prefixes} pairs={entry.patterns}", flush=True)
        if args.mode == "pilot":
            packed = None if args.scalar else PackedTable(search)
            rng = random.Random(5307900 + j)
            start = time.process_time()
            refined = 0
            for _ in range(args.samples):
                used, failures = evaluate(search, *entry.sample(rng), packed, args.crosscheck)
                assert not failures, failures
                refined += used
            elapsed = time.process_time() - start
            print(f"   sampled={args.samples} refined={refined} CPU_s={elapsed:.3f} "
                  f"ms/orbit={elapsed * 1000 / args.samples:.4f} "
                  f"projected_h={elapsed * entry.prefixes / args.samples / 3600:.3f}", flush=True)
        elif args.mode == "check":
            run(entry, None if args.scalar else PackedTable(search))


if __name__ == "__main__":
    main()
