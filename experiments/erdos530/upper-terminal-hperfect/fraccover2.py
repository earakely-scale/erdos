"""Exact fractional nhp covers and packings for EP2's k=5,7 hosts. See FRACCOVER2.md."""
from collections import Counter, defaultdict
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, pairwise
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ep
import ep2
import ep3


def light_odd_cycles(adj, weight, limit):
    """Generate each simple odd cycle of weight <= limit from its least vertex."""
    def extend(path, cost):
        start, last = path[0], path[-1]
        if len(path) >= 3 and len(path) % 2 and start in adj[last] and path[1] < last:
            yield path
        for v in adj[last]:
            if v > start and v not in path and cost + weight[v] <= limit:
                yield from extend((*path, v), cost + weight[v])

    for start in adj:
        if weight[start] <= limit:
            yield from extend((start,), weight[start])


def parity_distances(adj, weight, face, start):
    """Minimum arrival cost by parity from start, avoiding all face vertices after departure."""
    distance = {}
    queue = [(0, start, 0)]
    while queue:
        cost, u, parity = heappop(queue)
        if (u, parity) in distance:
            continue
        distance[u, parity] = cost
        for v in adj[u]:
            if v not in face and (v, 1 - parity) not in distance:
                heappush(queue, (cost + weight[v], v, 1 - parity))
    return distance


def verify_cover(adj, weight, denominator):
    # In a violating subdivision the four face costs sum to at most this integer.
    limit = (2 * (denominator - 1) + 4 * max(weight)) // 4
    face_count, centre_count = 0, 0
    least = None
    for cycle in light_odd_cycles(adj, weight, limit):
        face_count += 1
        face = set(cycle)
        face_cost = sum(weight[v] for v in face)
        dist = [parity_distances(adj, weight, face, v) for v in cycle]
        for h in adj.keys() - face:
            centre_count += 1
            # Entry b for contact i uses walks of length congruent to b+i (mod 2).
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


def central_translates(k, idx):
    """One odd face and three arms in the middle three rows, shifted around the strip."""
    m = k // 2
    upper, middle, lower = ([idx(r, c) for c in range(k)] for r in (m - 1, m, m + 1))
    paths = [
        [upper[0], middle[0], *lower, upper[0]],
        [middle[1], upper[1], upper[0]],
        [*middle[1:], middle[0]],
        [middle[1], lower[1]],
    ]
    def shift(v):
        r, c = divmod(v, k)
        return idx(r, c + 1) if c + 1 < k else idx(k - 1 - r, 0)

    edges = frozenset(tuple(sorted(uv)) for p in paths for uv in pairwise(p))
    seed = edges
    for _ in range(2 * k):
        yield edges
        edges = frozenset(tuple(sorted((shift(u), shift(v)))) for u, v in edges)
    assert edges == seed


def verify_packing(k, idx, place, routes, sites, sums, lengths, hadj, weight, denominator, masses):
    # Group all EP3 column members by the outermost row they use.
    families = [[] for _ in masses]
    for vertices, edges in ep3.column_family(k, k):
        row = min(v // k for v in vertices)
        families[row].append([tuple(sorted(e)) for e in edges])
    families[-1].extend(central_translates(k, idx))

    site_index = {s: i for i, s in enumerate(sites)}
    packing = defaultdict(Fraction)
    for family, mass in zip(families, masses):
        for edges in family:
            witness = frozenset(site_index[s] for e in edges for s in routes[e])
            packing[witness] += mass / len(family)

    cover_sites = {site_index[s]: weight[v] for v, s in place.items()}
    load = Counter()
    for witness, mass in packing.items():
        assert mass > 0
        _, _, cert = ep3.check_atom_full(sites, sums, lengths, sorted(witness), hadj, holes_check=True)
        assert cert is not None and cert[3] == cert[4] + 1
        assert sum(cover_sites.get(i, 0) for i in witness) == denominator
        for i in witness:
            load[i] += mass
    assert all(load[i] <= 1 for i in range(len(sites)))
    assert all(load[i] == 1 for i in cover_sites)
    return [len(f) for f in families], len(packing), sum(packing.values()), max(load.values())


def check(k, layer_weights, denominator, masses, expected):
    adj, idx, _, place, routes, sites, sums, lengths, _ = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    # embed_mobius calls check_embedding, verifying disjoint interiors and the full induced edge set.
    assert set(routes) == {(u, v) for u in adj for v in adj[u] if u < v}
    assert len(set(place.values())) == k * k
    for (u, v), path in routes.items():
        assert (path[0], path[-1]) == (place[u], place[v])
        assert len(path) >= 4 and len(path) % 2 == 0
    hadj = ep.host_adj(sites, sums, lengths)
    assert all(not (hadj[i] & hadj[j]) for i, j in combinations(range(len(sites)), 2) if hadj[i] >> j & 1)

    weight = [layer_weights[min(v // k, k - 1 - v // k)] for v in range(k * k)]
    limit, faces, centres, least = verify_cover(adj, weight, denominator)
    sizes, support, total, peak = verify_packing(k, idx, place, routes, sites, sums, lengths, hadj,
                                                weight, denominator, masses)
    assert total == Fraction(sum(weight), denominator) == expected
    print(f"k={k}, host sites={len(sites)}, grid vertices={len(weight)}, routed edges={len(routes)}")
    print(f"  grid layer weights={layer_weights}, denominator={denominator}, interior weight=0")
    print(f"  face-cost cutoff={limit}, light odd cycles={faces}, cycle/centre pairs={centres}")
    print(f"  least relaxed face + three-arm cost={least}, cover total={expected}")
    print(f"  family sizes={sizes}, family masses=" + ", ".join(map(str, masses)))
    print(f"  certified induced witnesses={support}, maximum site load={peak}, packing total={total}")
    print(f"  tau*_nhp={total}")


if __name__ == "__main__":
    check(5, [3, 5, 5], 60, [Fraction(1), Fraction(1, 4), Fraction(1, 2)], Fraction(7, 4))
    check(7, [25, 35, 49, 49], 784, [Fraction(1), Fraction(5, 7), Fraction(25, 112), Fraction(25, 56)],
          Fraction(267, 112))
