#!/usr/bin/env python3
"""Exact deletion distributions and a deterministic-seed hypergraph search."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from random import Random


def mask(vertices):
    return sum(1 << vertex for vertex in vertices)


def bits(subset):
    while subset:
        bit = subset & -subset
        yield bit
        subset ^= bit


def deletion_histogram(n, edges):
    """Count deletion masks by (number of deleted vertices, drop in tau)."""
    tau = [0] * (1 << n)
    for retained in range(1, 1 << n):
        for edge in edges:
            if retained & edge == edge:
                tau[retained] = 1 + min(tau[retained ^ bit] for bit in bits(edge))
                break
    full_tau = tau[-1]
    counts = Counter(
        (n - retained.bit_count(), full_tau - cover)
        for retained, cover in enumerate(tau)
    )
    return full_tau, counts


def distribution(n, counts, delta):
    probabilities = Counter()
    weights = [delta**k * (1 - delta)**(n - k) for k in range(n + 1)]
    for (deleted, drop), count in counts.items():
        probabilities[drop] += count * weights[deleted]
    assert sum(probabilities.values()) == 1
    return dict(sorted(probabilities.items()))


def expansion(q, private_per_pair=1):
    edges = []
    leaf = q
    for pair in combinations(range(q), 2):
        edges.append(mask((*pair, *range(leaf, leaf + private_per_pair))))
        leaf += private_per_pair
    return leaf, tuple(edges)


def sidon_conflicts(values):
    """Find supports of all equal sums of different unordered pairs."""
    sums = {}
    edges = set()
    for i, j in combinations_with_replacement(range(len(values)), 2):
        value = values[i] + values[j]
        for a, b in sums.get(value, ()):
            edges.add(mask({a, b, i, j}))
        sums.setdefault(value, []).append((i, j))
    return edges


def check_sidon_expansion(q):
    n, edges = expansion(q, private_per_pair=2)
    values = [8**i for i in range(q)]
    for anchor_index, (i, j) in enumerate(combinations(range(q), 2), start=q):
        anchor = 8**anchor_index
        values.extend((anchor, anchor + values[i] - values[j]))
    assert len(set(values)) == n and min(values) > 0
    assert sidon_conflicts(values) == set(edges)


def hill_climb(n, rank, delta, objective, random):
    possible = [mask(vertices) for k in range(2, rank + 1)
                for vertices in combinations(range(n), k)]
    weights = [delta**k * (1 - delta)**(n - k) for k in range(n + 1)]

    def score(edges):
        tau, counts = deletion_histogram(n, sorted(edges))
        if not tau:
            return Fraction(0)
        if objective == "single":
            return Fraction(counts[1, 1], tau)
        expectation = sum(count * drop * weights[deleted]
                          for (deleted, drop), count in counts.items())
        return expectation / (delta * tau)

    best, best_edges = Fraction(-1), []
    for initial in (random.sample(possible, 2 * n), expansion(4)[1]):
        current = set(initial)
        value = score(current)
        if value > best:
            best, best_edges = value, sorted(current)
        for _ in range(140):
            candidate = current ^ {random.choice(possible)}
            candidate_score = score(candidate)
            if candidate_score >= value:
                current, value = candidate, candidate_score
            if value > best:
                best, best_edges = value, sorted(current)
    return best, best_edges


def main():
    delta = Fraction(1, 20)
    for private_per_pair, max_q in ((1, 4), (2, 4)):
        for q in range(2, max_q + 1):
            n, edges = expansion(q, private_per_pair)
            tau, counts = deletion_histogram(n, edges)
            assert tau == q - 1 and counts[1, 1] == n
            probabilities = distribution(n, counts, delta)
            ratio = sum(drop * chance for drop, chance in probabilities.items()) / (delta * tau)
            assert ratio >= Fraction(n, tau) * (1 - delta)**(n - 1)
            print(f"expansion q={q}, private={private_per_pair}, n={n}, tau={tau}")
            print(f"  distribution={[(drop, str(p)) for drop, p in probabilities.items()]}")
            print(f"  normalized expectation={ratio} ({float(ratio):.6f})")

    # One graph edge is lost exactly when either endpoint is deleted.
    tau, counts = deletion_histogram(2, [mask((0, 1))])
    assert tau == 1 and distribution(2, counts, delta)[1] == 1 - (1 - delta)**2

    for q in range(2, 9):
        check_sidon_expansion(q)

    random = Random(530)
    for rank in (3, 4):
        for objective in ("single", "expectation"):
            value, edges = hill_climb(10, rank, delta, objective, random)
            print(f"search rank={rank}, {objective}={value} ({float(value):.6f}), edges={edges}")


if __name__ == "__main__":
    main()
