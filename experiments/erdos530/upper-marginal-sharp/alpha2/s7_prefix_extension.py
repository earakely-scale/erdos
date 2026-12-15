"""Upper bounds for arbitrary extensions of an ordered edge prefix (S7girth7.md)."""

import itertools
import math
from collections import Counter
from functools import lru_cache

from s7_beyond import adjacency, bits, cycle_edges, distances, edges, odd_cycles, odd_girth, pivots
from s7_beyond import rule_from_orders, submasks, vertices
from s7_graphs import automorphisms


def mask_of(edge):
    u, v = edge
    return (1 << u) | (1 << v)


def best_tail(candidates, weights):
    """Maximize the sum of rewards of the first eligible structure on each input."""
    rows = []
    for subset, counts in weights.items():
        eligible = sum(1 << j for j, c in enumerate(candidates) if c & subset == c)
        rewards = [sum(counts.get(v, 0) for v in bits(c)) for c in candidates]
        rows.append((eligible, rewards))

    @lru_cache(None)
    def best(used):
        uncovered = [(mask, scores) for mask, scores in rows if not mask & used]
        if not uncovered:
            return 0
        # A structure covering no new input can be moved to the end.
        allowed = 0
        for mask, _ in uncovered:
            allowed |= mask
        result = 0
        for bit in bits(allowed):
            j = bit.bit_length() - 1
            gain = sum(scores[j] for mask, scores in uncovered if mask & bit)
            result = max(result, gain + best(used | bit))
        return result

    return best(0)


def best_tail_by_loss(candidates, weights):
    """The same optimum, memoized by the outstanding inputs."""
    # Start with the sum of the separate row maxima and minimize the lost reward.
    cover = [0] * len(candidates)
    penalties = [{} for _ in candidates]
    loss_rows = [0] * len(candidates)
    upper = unresolved = 0
    members = [tuple(bits(c)) for c in candidates]
    for row, (subset, counts) in enumerate(weights.items()):
        scores = [(j, sum(counts.get(v, 0) for v in members[j]))
                  for j, c in enumerate(candidates) if c & subset == c]
        peak = max((score for _, score in scores), default=0)
        upper += peak
        if all(score == peak for _, score in scores):
            continue
        bit = 1 << row
        unresolved |= bit
        for j, score in scores:
            cover[j] |= bit
            loss = peak - score
            if loss:
                penalties[j][loss] = penalties[j].get(loss, 0) | bit
                loss_rows[j] |= bit

    @lru_cache(None)
    def min_loss(remaining):
        if not remaining:
            return 0
        # A candidate optimal on every row it still covers can move to the front.
        for j, covered in enumerate(cover):
            if remaining & covered and not remaining & loss_rows[j]:
                return min_loss(remaining & ~covered)
        choices = []
        for j, covered in enumerate(cover):
            if remaining & covered:
                loss = sum(k * (remaining & mask).bit_count() for k, mask in penalties[j].items())
                choices.append((loss, remaining & ~covered))
        best = upper
        for loss, tail in sorted(choices):
            if loss >= best:
                break
            best = min(best, loss + min_loss(tail))
        return best

    return upper - min_loss(unresolved)


class Extension:
    def __init__(self, adj, prefix, support, has_edge):
        self.support = support
        self.has_edge = has_edge
        self.winner = rule_from_orders(adj, prefix, ())
        self.pv = pivots(len(adj), self.winner)
        listed = set(map(mask_of, prefix))
        internal = [mask_of(pair) for pair in edges(adj)]
        self.candidates = [e for e in internal if e & ~support == 0 and e not in listed]
        self.candidates.extend(bits(support))
        early_adj = adjacency(len(adj), prefix)
        unseen = support
        components = 0
        bipartite = True
        while unseen:
            distance = distances(early_adj, support, next(vertices(unseen)))
            for u, d in distance.items():
                unseen ^= 1 << u
                if any(distance[v] % 2 == d % 2 for v in vertices(early_adj[u])):
                    bipartite = False
            components += 1
        self.separating = 2 ** components if bipartite else 0

    def bound(self, shared, *, table_only=False, tail_solver=best_tail):
        """Return (upper numerator, both-inactive split count, whether the tail was used)."""
        w, pv = self.winner, self.pv
        fixed = inactive = mixed = 0
        unresolved = []
        for s in submasks(self.support ^ shared):
            x, y = shared | s, self.support ^ s
            if w[x] and w[y]:
                fixed += (pv[x] & pv[y]).bit_count()
            elif not w[x] and not w[y]:
                inactive += 1
            elif w[x]:
                # The reversed orientation has the same list of inside assignments.
                present = pv[x] & y
                mixed += (w[x] & ~y).bit_count() + bool(present) + self.has_edge[present]
                unresolved.append((pv[x], y))
        base = fixed + 4 * inactive
        coarse = base + 2 * mixed
        assert inactive == (0 if shared else self.separating)
        if table_only or coarse <= 2 << (self.support ^ shared).bit_count():
            return coarse, inactive, False

        forced = 0
        weights = {}
        for possible, y in unresolved:
            for v in bits(possible):
                subset = y | v
                if w[subset]:
                    forced += bool(w[subset] & v)
                else:
                    weights.setdefault(subset, Counter())[v] += 1
        optimum = tail_solver(self.candidates, weights)
        # Both upper bounds are valid. Their relative size can depend on the relaxation.
        return min(coarse, base + 2 * (forced + optimum)), inactive, True


class PrefixSearch:
    """Ordered prefixes whose first non-bipartite induced endpoint set is all of adj."""

    def __init__(self, adj):
        n = len(adj)
        self.adj = adj
        self.full = (1 << n) - 1
        self.pairs = edges(adj)
        self.edge_masks = list(map(mask_of, self.pairs))
        self.has_edge = [any(x & e == e for e in self.edge_masks) for x in range(1 << n)]
        cycles = [mask for _, mask in odd_cycles(adj)]
        self.nonbip = [any(c & ~x == 0 for c in cycles) for x in range(1 << n)]
        for x in range(1 << n):
            induced = [row & x if x & (1 << v) else 0 for v, row in enumerate(adj)]
            assert self.nonbip[x] == (odd_girth(induced) <= n)
        self.actions = [
            tuple(self.pairs.index(tuple(sorted((perm[u], perm[v])))) for u, v in self.pairs)
            for perm in automorphisms(adj)
        ]

    def orbits(self):
        """Yield (edge indices in order, newly added vertices, labelled orbit size)."""
        def visit(order, support, stabilizer):
            for j, edge in enumerate(self.edge_masks):
                if j in order or any(action[j] < j for action in stabilizer):
                    continue
                extended = (*order, j)
                enlarged = support | edge
                if not self.nonbip[enlarged]:
                    yield from visit(extended, enlarged, [a for a in stabilizer if a[j] == j])
                elif enlarged == self.full:
                    fixed = sum(a[j] == j for a in stabilizer)
                    yield extended, self.full ^ support, len(self.actions) // fixed
        yield from visit((), 0, self.actions)


def check_small_prefixes(name, adj):
    """Check the table and recurrence on every prefix, then recount labelled orders."""
    search = PrefixSearch(adj)
    stats = Counter()
    for order, added, orbit in search.orbits():
        prefix = [search.pairs[i] for i in order]
        extension = Extension(adj, prefix, search.full, search.has_edge)
        stats["prefixes"] += 1
        stats["edge orders"] += orbit * math.factorial(len(search.pairs) - len(order))
        for shared in submasks(added):
            numerator, _, refined = extension.bound(shared)
            splits = 1 << (search.full ^ shared).bit_count()
            assert numerator <= 2 * splits, (name, order, shared, numerator, splits)
            stats["patterns"] += 1
            stats["refined"] += refined
    assert stats["prefixes"]
    # Independent orbit-coverage check, in all labelled orders without pruning.
    total = 0
    for order in itertools.permutations(search.edge_masks):
        support = 0
        for e in order:
            support |= e
            if search.nonbip[support]:
                total += support == search.full
                break
    assert total == stats["edge orders"]
    print(f"{name} as first non-bipartite induced support: {stats['prefixes']} prefix orbits, "
          f"{stats['patterns']} prefix/intersection pairs after the bipartite reduction, "
          f"{stats['refined']} using the projected tail; {total} labelled edge orders.", flush=True)
    return stats


def brute_projection():
    """Directly permute every projected tail for one of the prefixes needing refinement."""
    cycle = cycle_edges(7)
    adj = adjacency(7, cycle)
    full = 127
    listed = [cycle[i] for i in (0, 6, 5, 1, 4, 2)]
    edge_masks = list(map(mask_of, cycle))
    has_edge = [any(e & x == e for e in edge_masks) for x in range(128)]
    extension = Extension(adj, listed, full, has_edge)
    assert len(extension.candidates) == 8
    upper, _, refined = extension.bound(0)
    assert refined
    # One row per forced input. Recompute the reward directly from the prefix winners.
    prefix = list(map(mask_of, listed))
    def first(x):
        return next((e for e in prefix if e & x == e), 0)

    forced = {x: sum(v for v in bits(full) if first(x | v) & v) for x in range(128)}
    base = 0
    rows = {}
    for x in range(128):
        y = full ^ x
        if first(x) and first(y):
            base += (forced[x] & forced[y]).bit_count()
        elif not first(x) and not first(y):
            base += 4
        elif first(x):
            for v in bits(forced[x]):
                subset = y | v
                if first(subset):
                    base += 2 * bool(first(subset) & v)
                else:
                    rows.setdefault(subset, []).append(v)
    maximum = 0
    for tail in itertools.permutations(extension.candidates):
        reward = 0
        for subset, requests in rows.items():
            winner = next(c for c in tail if c & subset == c)
            reward += sum(bool(winner & v) for v in requests)
        maximum = max(maximum, base + 2 * reward)
    assert maximum == upper <= 256
    print(f"C7 projection cross-check: enumerating 40,320 tails and evaluating the recurrence "
          f"both give {upper}/128.",
          flush=True)


def first_induced(order, cycles):
    support = 0
    for i, edge in enumerate(order):
        enlarged = support | mask_of(edge)
        if any(mask & ~enlarged == 0 for mask, _ in cycles):
            return i + 1, support, enlarged
        support = enlarged
    raise ValueError("The graph has no odd cycle.")


def compare_extension(adj, order, cycles, intersections, actual_pv, packed=None, lanes=None):
    """Compare the small-support certificate to the actual rule with each exterior fixed."""
    stop, old, core = first_induced(order, cycles)
    if core.bit_count() > 8:
        return 0
    full = (1 << len(adj)) - 1
    outside = full ^ core
    internal = [mask_of(pair) for pair in edges(adj) if mask_of(pair) & ~core == 0]
    has_edge = {x: any(e & x == e for e in internal) for x in submasks(core)}
    extension = Extension(adj, order[:stop], core, has_edge)
    bounds = {i: extension.bound(i)[0] for i in submasks(core ^ old)}
    le = lanes.le if lanes else int.__le__
    checked = 0
    for shared in intersections:
        if shared & old:
            # The bipartite old support contains all common pivots by S7beyond §1.
            continue
        i = shared & core
        for so in submasks(outside & ~shared):
            xo, yo = (shared & outside) | so, outside ^ so
            total = 0
            for s in submasks(core ^ i):
                x, y = i | s, core ^ s
                ex, ey = extension.winner[x], extension.winner[y]
                if not ex and ey:
                    x, y, ex, ey = y, x, ey, ex
                    left, right = yo | x, xo | y
                else:
                    left, right = xo | x, yo | y
                if ex and ey:
                    ceiling = (extension.pv[x] & extension.pv[y]).bit_count()
                elif ex:
                    present = extension.pv[x] & y
                    ceiling = (ex & ~y).bit_count() + bool(present) + has_edge[present]
                else:
                    ceiling = 4
                if packed:
                    count = sum(a & b for a, b in zip(packed[left], packed[right]))
                    assert lanes.le(count, ceiling)
                    if ex and ey:
                        assert count == ceiling * lanes.unit
                else:
                    common = actual_pv[left] & actual_pv[right]
                    count = common.bit_count()
                    assert count <= ceiling and not (ex and common & outside)
                    if ex and ey:
                        assert common == extension.pv[x] & extension.pv[y]
                total += count
            assert le(total, bounds[i])
            checked += 1
    return checked
