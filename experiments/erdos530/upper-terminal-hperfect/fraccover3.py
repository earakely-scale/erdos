"""Exact fractional nhp cover and packing for EP2's nine-row Mobius host. See FRACCOVER3.md.

Reuses fraccover2.py unchanged: parity_distances for the three-arm bound and
verify_packing for the certified witnesses. The only new piece is a pruned
enumeration of light odd cycles, needed because FRACCOVER2's plain search does
not finish at k=9; at k=5 and k=7 the two enumerations are asserted equal.
"""
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ep
import ep2
import fraccover2


def layer_weights(k):
    """Conjectured closed form: w_d = (k-2)^(m-1-d) k^d for d < m, w_m = w_(m-1), D = (2k+2) k^(m-1)."""
    m = k // 2
    w = [(k - 2) ** (m - 1 - d) * k ** d for d in range(m)]
    return w + [w[-1]], (2 * k + 2) * k ** (m - 1)


def family_masses(k):
    """Masses solving 'load one on every grid layer' for the column families and the central translates."""
    m = k // 2
    mu = []
    for a in range(m - 1):
        # Layer a (2k vertices): 2k from family a, 4 from each outer family.
        mu.append((Fraction(2 * k) - 4 * sum(mu)) / (2 * k))
    # Layers m-1 (2k vertices) and m (k vertices) with unknowns mu_{m-1}, central c:
    #   4*S + 2k*mu_{m-1} + (k+2)*c = 2k,   2*S + 2*mu_{m-1} + k*c = k,   S = sum of outer masses.
    s = Fraction(sum(mu))
    # Eliminate mu_{m-1}: multiply the second by k and subtract the first.
    c = (k * (k - 2 * s) - (2 * k - 4 * s)) / (k * k - (k + 2))
    last = (k - 2 * s - k * c) / 2
    assert 4 * s + 2 * k * last + (k + 2) * c == 2 * k and 2 * s + 2 * last + k * c == k
    return mu + [last, c]


def algebra_check(kmax):
    """For odd 3 <= k <= kmax: both closed forms solve their layer equations, are positive, and
    total k/2 - k^2 (1-2/k)^m / (2(k+1)). No graph is built; this is the LP bookkeeping only."""
    for k in range(3, kmax + 1, 2):
        m = k // 2
        w, denominator = layer_weights(k)
        mu = family_masses(k)
        size = [2 * k] * m + [k]
        # Layer counts of column member a (a < m) and of the central member, as in FRACCOVER2 §2.
        profiles = [[0] * a + [2 * k] + [4] * (m - 1 - a) + [2] for a in range(m)]
        profiles.append([0] * (m - 1) + [k + 2, k])
        assert all(sum(p[d] * w[d] for d in range(m + 1)) == denominator for p in profiles)
        assert all(sum(mu[i] * profiles[i][d] for i in range(m + 1)) == size[d] for d in range(m + 1))
        assert min(w) > 0 and min(mu) > 0
        total = Fraction(sum(s * x for s, x in zip(size, w)), denominator)
        assert total == sum(mu) == Fraction(k, 2) - Fraction(k * k, 2 * (k + 1)) * Fraction(k - 2, k) ** m
    print(f"closed-form layer equations, positivity and total checked for odd 3 <= k <= {kmax}")


def light_odd_cycles_pruned(adj, weight, limit):
    """Same output as fraccover2.light_odd_cycles, pruning paths that cannot close within limit.

    For the least vertex `start`, back[v] is the least weight of the vertices strictly between v
    and start on a path through vertices > start. A path ending at v with cost c closes into a
    cycle of cost at least c + back[v], so it is dropped when that exceeds limit.
    """
    for start in adj:
        if weight[start] > limit:
            continue
        arrive = {start: 0}
        queue = [(0, start)]
        while queue:
            cost, u = heappop(queue)
            if cost > arrive[u]:
                continue
            for v in adj[u]:
                if v > start and cost + weight[v] < arrive.get(v, limit + 1):
                    arrive[v] = cost + weight[v]
                    heappush(queue, (cost + weight[v], v))
        back = {v: g - weight[v] for v, g in arrive.items() if v != start}

        def extend(path, cost):
            last = path[-1]
            if len(path) >= 3 and len(path) % 2 and start in adj[last] and path[1] < last:
                yield path
            for v in adj[last]:
                if v > start and v not in path and v in back and cost + weight[v] + back[v] <= limit:
                    yield from extend((*path, v), cost + weight[v])

        yield from extend((start,), weight[start])


def verify_cover(adj, weight, denominator):
    """fraccover2.verify_cover with the pruned enumeration; returns the same statistics."""
    limit = (2 * (denominator - 1) + 4 * max(weight)) // 4
    face_count, centre_count = 0, 0
    least = None
    for cycle in light_odd_cycles_pruned(adj, weight, limit):
        face_count += 1
        face = set(cycle)
        face_cost = sum(weight[v] for v in face)
        dist = [fraccover2.parity_distances(adj, weight, face, v) for v in cycle]
        for h in adj.keys() - face:
            centre_count += 1
            arms = [(d.get((h, i % 2)), d.get((h, 1 - i % 2))) for i, d in enumerate(dist)]
            for first, second, third in combinations(arms, 3):
                for b in (0, 1):
                    costs = (first[b], second[1 - b], third[b])
                    if None in costs:
                        continue
                    bound = face_cost + sum(costs) - 2 * weight[h]
                    assert bound >= denominator, (cycle, h, costs, bound)
                    if least is None or bound < least:
                        least = bound
    assert least == denominator
    return limit, face_count, centre_count, least


def check(k, expected):
    started = time.time()
    weights, denominator = layer_weights(k)
    masses = family_masses(k)
    adj, idx, _, place, routes, sites, sums, lengths, _ = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    # The same host checks as fraccover2.check.
    assert set(routes) == {(u, v) for u in adj for v in adj[u] if u < v}
    assert len(set(place.values())) == k * k
    for (u, v), path in routes.items():
        assert (path[0], path[-1]) == (place[u], place[v])
        assert len(path) >= 4 and len(path) % 2 == 0
    hadj = ep.host_adj(sites, sums, lengths)
    assert all(not (hadj[i] & hadj[j]) for i, j in combinations(range(len(sites)), 2) if hadj[i] >> j & 1)

    weight = [weights[min(v // k, k - 1 - v // k)] for v in range(k * k)]
    if k <= 7:
        limit = (2 * (denominator - 1) + 4 * max(weight)) // 4
        plain = sorted(fraccover2.light_odd_cycles(adj, weight, limit))
        assert plain == sorted(light_odd_cycles_pruned(adj, weight, limit))
    limit, faces, centres, least = verify_cover(adj, weight, denominator)
    sizes, support, total, peak = fraccover2.verify_packing(
        k, idx, place, routes, sites, sums, lengths, hadj, weight, denominator, masses)
    assert total == Fraction(sum(weight), denominator) == expected
    print(f"k={k}, host sites={len(sites)}, grid vertices={len(weight)}, routed edges={len(routes)}")
    print(f"  grid layer weights={weights}, denominator={denominator}, interior weight=0")
    print(f"  face-cost cutoff={limit}, light odd cycles={faces}, cycle/centre pairs={centres}")
    print(f"  least relaxed face + three-arm cost={least}, cover total={expected}")
    print(f"  family sizes={sizes}, family masses=" + ", ".join(map(str, masses)))
    print(f"  certified induced witnesses={support}, maximum site load={peak}, packing total={total}")
    print(f"  tau*_nhp={total}")
    print(f"k={k} took {time.time() - started:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    # The closed form reproduces FRACCOVER2's k=5,7 weights and masses.
    assert layer_weights(5) == ([3, 5, 5], 60)
    assert family_masses(5) == [1, Fraction(1, 4), Fraction(1, 2)]
    assert layer_weights(7) == ([25, 35, 49, 49], 784)
    assert family_masses(7) == [1, Fraction(5, 7), Fraction(25, 112), Fraction(25, 56)]
    algebra_check(25)
    ks = [int(a) for a in sys.argv[1:]] or [3, 5, 7, 9]
    expected = {3: Fraction(9, 8), 5: Fraction(7, 4), 7: Fraction(267, 112), 9: Fraction(44001, 14580)}
    for k in ks:
        check(k, expected[k])
