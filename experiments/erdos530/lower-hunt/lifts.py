"""Search finite lists of cyclic and parabola lifts; return integer witnesses."""

from collections import defaultdict
from heapq import nlargest
from itertools import combinations
from random import Random

from hosts import is_sidon, next_prime, ruzsa, search_primes


def double_fibres(fibres):
    """Match fibres to distinct positive gaps. Use the first 12 sorted points per fibre."""
    pairs = [{b-a: (a, b) for a, b in combinations(f[:12], 2)} for f in fibres]
    owner = {}

    def assign(i, seen):
        for gap in pairs[i]:
            if gap in seen:
                continue
            seen.add(gap)
            if gap not in owner or assign(owner[gap], seen):
                owner[gap] = i
                return True
        return False

    for i in range(len(fibres)):
        assign(i, set())
    chosen = [[f[0]] for f in fibres]
    for gap, i in owner.items():
        chosen[i] = pairs[i][gap]
    return tuple(sorted(a for pair in chosen for a in pair))


def cyclic_candidates(points, labels, template, m):
    bins = defaultdict(list)
    for a, r in zip(points, labels, strict=True):
        if r is not None:
            bins[r].append(a)
    # Score every translate by one representative per occupied label, plus
    # one bonus per distinct gap offered by the first two points of a fibre.
    scores = [0] * m
    gap_labels = defaultdict(list)
    for r, fibre in bins.items():
        for s in template:
            scores[(r-s) % m] += 1
        if len(fibre) >= 2:
            gap_labels[fibre[1]-fibre[0]].append(r)
    for labels_with_gap in gap_labels.values():
        shifts = {(r-s) % m for r in labels_with_gap for s in template}
        for t in shifts:
            scores[t] += 1
    for t in nlargest(3, range(m), key=scores.__getitem__):
        selected = [bins[r] for s in template if (r := (s+t) % m) in bins]
        witness = double_fibres(selected)
        assert len(witness) >= scores[t]
        yield t, witness


def parabola_candidates(host, q):
    # Each occupied vector (u,v) lies on the vertical translate v-u^2.
    for a, b, c, d in [(1, 0, 0, 1), (0, 1, 1, 0), (1, 1, 0, 1),
                       (1, 0, 1, 1), (1, q//2, 0, 1), (2, 1, 1, 1)]:
        fibres = defaultdict(list)
        for value in host.points:
            x, y = host.chart[value]
            u, v = (a*x+b*y) % q, (c*x+d*y) % q
            fibres[u, v].append(value)
        translates = defaultdict(list)
        for (u, v), fibre in fibres.items():
            translates[(v-u*u) % q].append(fibre)
        for t, selected in translates.items():
            yield [a, b, c, d, t], double_fibres(selected)


def search_lifts(host):
    points = host.points
    n = len(points)
    best = {}

    def record(method, parameters, witness):
        if method not in best or len(witness) > len(best[method][1]):
            best[method] = (parameters, witness)

    if host.planted_sidon:
        record("plant", [], host.planted_sidon)
    model = host.integer_model()
    for q in search_primes(n):
        template, m = ruzsa(q)
        assert is_sidon(template, m)

        def cyclic(method, parameters, labels):
            for t, witness in cyclic_candidates(points, labels, template, m):
                record(method, [q, *parameters, t], witness)

        cyclic("cyclic", [], (a % m for a in points))
        if host.chart:
            coords = [host.chart[a] for a in points]
            width = max(x for x, y in coords) - min(x for x, y in coords) + 1
            height = max(y for x, y in coords) - min(y for x, y in coords) + 1
            for u, v in [(1, width), (height, 1), (q + 1, 1), (1, q - 1)]:
                cyclic("chart", [u, v], ((u*x+v*y) % m for x, y in coords))
            for parameters, witness in parabola_candidates(host, q):
                record("parabola", [q, *parameters], witness)

        prime = next_prime(max(model[-1]-model[0]+1, 8*m+1))
        stop = m*(prime//(2*m))
        rng = Random(530 + q)
        for _ in range(6):
            u, v = rng.randrange(1, prime), rng.randrange(prime)
            residues = ((u*a + v) % prime for a in model)
            cyclic("window", [prime, u, v], (r % m if r < stop else None for r in residues))

    for _, witness in best.values():
        assert set(witness) <= set(points) and len(witness) == len(set(witness))
        assert is_sidon(witness)
    return best
