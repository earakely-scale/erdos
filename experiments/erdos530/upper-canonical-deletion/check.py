"""Exact constants and finite checks for the graph refinement in NOTES.md."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
from runpy import run_path


previous = run_path(str(Path(__file__).resolve().parents[1] / "hypergraph-deletion" / "check.py"))
sidon_conflicts = previous["sidon_conflicts"]
bits = previous["bits"]


def check_constants(k, deficit_limit, minimum_host_factor):
    delta = Q(2, 5 * k)
    sigma = 12 * delta / 17
    saving = delta / 5
    gap = delta - sigma - k * delta * sigma
    m0 = 2**256
    n0 = m0**2
    assert gap == delta / 85 and gap >= Q(1, 765000)
    assert 0 < delta < Q(1, 2) and 1 + k * sigma < 2
    assert sigma <= deficit_limit and m0 * sigma**2 >= minimum_host_factor

    # At the lower endpoint log m <= 256, log M <= 512. The proof
    # differentiates the normalized terms to control all larger m.
    assert 3240000 / sigma <= (2**12)**3
    assert 512**4 == (2**12)**3
    assert (2**85)**3 < m0
    initial_count = Q(2 * 2**12 * 2**12, 2**85) + Q(512, m0)
    graph_count = Q(96 * 256, 2**64)
    finite_error = Q(52, 2**32) + Q(64, 2**64)
    assert (2**32)**8 == m0
    assert (2**64)**4 == m0
    assert 96 * 8 < 28**2 and 52 + 64 + 28 == 144
    assert initial_count + graph_count < gap**2 / 8
    assert finite_error < gap / 2
    assert gap**2 * m0 / 8 > 2

    keep = 1 - delta - delta**2
    trimming_slack = (1 - saving)**2 * keep - (1 - sigma)**2
    assert trimming_slack == (delta / 85 - (Q(14, 25) + Q(144, 289)) * delta**2
                              + (9 - delta) * delta**3 / 25)
    assert Q(1, 2) < keep < 1 and trimming_slack > 0
    assert delta**2 * n0 >= 2 and delta**3 * n0 > 32
    print(f"K={k}  delta={delta}  sigma={sigma}  gap={gap}  saving={saving}"
          f"  N>=2^512  trimming slack={trimming_slack}")


def check_sharper_threshold():
    """Check the K=96 endpoint used in the paper, using only rational bounds."""
    m0 = 2**181
    delta, sigma = Q(1, 240), Q(1, 340)
    gap = delta - sigma - 96 * sigma * delta
    assert gap == Q(1, 20400) and m0 * sigma**2 >= 10**14

    log_two_bound = Q(7, 10)
    assert 1 + log_two_bound + log_two_bound**2 / 2 + log_two_bound**3 / 6 > 2
    assert 362 * log_two_bound < 256
    assert 3240000 / sigma < (2**11)**3 and 256**4 < (2**11)**3
    assert (2**60)**3 < m0 and (2**22)**8 < m0
    assert Q(19, 16)**4 < 2 and m0 == 2 * (2**45)**4
    cover_count = Q(2 * 2**11 * 2**11, 2**60) + Q(256, m0)
    graph_count = 96 * 181 * log_two_bound * Q(16, 19 * 2**45)
    assert cover_count + graph_count < gap**2 / 8
    assert Q(52, 2**22) + Q(64, 2**45) < gap / 2
    assert gap**2 * m0 / 8 > 2
    assert delta**2 * m0**2 > 2 and delta**3 * m0**2 > 32
    print("K=96  N>=2^362  both entropy terms and both probability bounds pass.")


def check_difference_counts():
    host = range(1, 13)
    for subset in range(1 << len(host)):
        values = [v for i, v in enumerate(host) if subset >> i & 1]
        supports = sidon_conflicts(values)
        triples = sum(edge.bit_count() == 3 for edge in supports)
        quadruples = sum(edge.bit_count() == 4 for edge in supports)
        differences = Counter(b - a for a, b in combinations(values, 2))
        assert sum(comb(count, 2) for count in differences.values()) == triples + 2 * quadruples
        assert triples <= len(values) + quadruples
        assert sum(count - 1 for count in differences.values()) <= len(values) + 3 * quadruples

        if subset % 67:
            continue
        # Check the continuous overlap identity at a nonintegral width.
        width = Q(7, 2)
        endpoints = sorted({w for v in values for w in (v, v + width)})
        integral = second_moment = Q(0)
        for left, right in zip(endpoints, endpoints[1:]):
            count = sum(v <= left < v + width for v in values)
            integral += (right - left) * count
            second_moment += (right - left) * count**2
        overlaps = sum(count * max(0, width - d) for d, count in differences.items())
        assert integral == width * len(values)
        assert second_moment == integral + 2 * overlaps
        assert integral**2 <= (len(host) + width) * second_moment
    print("All 4096 subsets of [1,12] pass the multiplicity count.")


def graph_independence(n, edges):
    """Return the exact independence number for each induced vertex mask."""
    neighbors = {1 << i: 0 for i in range(n)}
    for pair in edges:
        a = pair & -pair
        b = pair ^ a
        neighbors[a] |= b
        neighbors[b] |= a
    alpha = [0] * (1 << n)
    for vertices in range(1, 1 << n):
        first = vertices & -vertices
        rest = vertices ^ first
        alpha[vertices] = max(alpha[rest], 1 + alpha[rest & ~neighbors[first]])
    return alpha


def small_core(vertices, alpha):
    cover = vertices.bit_count() - alpha[vertices]
    return next(w for w in range(vertices + 1)
                if w & vertices == w and w.bit_count() <= 2 * cover
                and w.bit_count() - alpha[w] == cover)


def check_graph_cores():
    n = 5
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    full = (1 << n) - 1
    for code in range(1 << len(pairs)):
        alpha = graph_independence(n, [pair for i, pair in enumerate(pairs) if code >> i & 1])
        core = small_core(full, alpha)
        for retained in range(full + 1):
            losses = (full & ~retained & ~core).bit_count()
            assert alpha[retained] <= alpha[full] - losses
    print("All 1024 graphs on five vertices pass the core and all deletion-mask checks.")


def first_query(family, size, threshold):
    counts = Counter(sum(query) for edge in family for query in combinations(bits(edge), size))
    return min((query for query, degree in counts.items() if degree >= threshold), default=0)


def inside(edge, vertices):
    return edge & vertices == edge


def refine(n, quadruples, target, level, observed):
    """Run the five rules with fixed tie breaking, and test the target after each query."""
    vertices = (1 << n) - 1
    graph = set()
    triples = set()
    recorded = 0
    graph_insertions = triple_insertions = yes_steps = steps = 0
    while True:
        assert target & ~vertices == recorded
        assert all(not inside(edge, target & vertices) for edge in graph | triples)
        active = [q for q in quadruples if inside(q, vertices)
                  and not any(inside(edge, q) for edge in graph | triples)]
        queries = ((graph, 1, level), (triples, 2, level), (triples, 1, level**2),
                   (active, 2, level**2), (active, 1, level**3))
        for rule, (family, size, threshold) in enumerate(queries, 1):
            query = first_query(family, size, threshold)
            if query:
                break
        else:
            break
        steps += 1
        yes = inside(query, target)
        observed.add((rule, yes))
        remove = 0
        new_pairs = set()
        new_triples = set()
        if yes:
            yes_steps += 1
            recorded |= query
            remove = query
            link = {edge ^ query for edge in family if inside(query, edge)}
            assert len(link) >= threshold
            if rule in (1, 2):
                for vertex in link:
                    remove |= vertex
            elif rule in (3, 4):
                new_pairs = link
            else:
                new_triples = link
        elif size == 1:
            remove = query
        else:
            new_pairs = {query}
        assert not graph & new_pairs and not triples & new_triples
        graph_insertions += len(new_pairs)
        triple_insertions += len(new_triples)
        vertices &= ~remove
        graph = {p for p in graph | new_pairs if inside(p, vertices)}
        triples = {t for t in triples | new_triples if inside(t, vertices)
                   and not any(inside(p, t) for p in graph)}
        assert not first_query(graph, 1, 2 * level)
        assert not first_query(triples, 1, 2 * level**2 + 1)
        assert not first_query(triples, 2, 2 * level + 1)
    assert steps <= n + comb(n, 2)
    assert graph_insertions <= 2 * n * level
    assert triple_insertions <= 6 * n * level**2
    assert level * yes_steps <= 12 * n and level * recorded.bit_count() <= 24 * n
    independent_quads = sum(inside(q, vertices) and not any(inside(p, q) for p in graph)
                            for q in quadruples)
    assert 4 * independent_quads <= n * (level**3 + 8 * level**2)
    return recorded, vertices, graph


def check_refinements():
    rng = Random(530)
    observed = set()
    runs = 0
    # The small level exercises the rules at machine-checkable sizes.
    # All combinatorial degree and charging arguments hold for every level >= 3.
    for n, length in ((17, 17), (25, 49), (30, 100), (36, 120)):
        values = sorted(rng.sample(range(1, length + 1), n))
        conflicts = sorted(sidon_conflicts(values))
        quadruples = [edge for edge in conflicts if edge.bit_count() == 4]
        for _ in range(20):
            order = list(range(n))
            rng.shuffle(order)
            target = 0
            for v in order:
                candidate = target | (1 << v)
                if not any(inside(edge, candidate) for edge in conflicts):
                    target = candidate
            recorded, vertices, graph = refine(n, quadruples, target, 3, observed)
            assert inside(target, recorded | vertices)
            assert not any(inside(p, target & vertices) for p in graph)
            runs += 1
    # This target retains the vertex queried by rule 3 after several triple insertions.
    values = [5, 21, 23, 26, 28, 30, 31, 43, 45, 46, 47, 50, 60, 63, 64, 68,
              70, 72, 73, 75, 85, 89, 90]
    chosen = {5, 21, 26, 28, 60, 64, 72, 75, 89}
    target = sum(1 << i for i, v in enumerate(values) if v in chosen)
    conflicts = sidon_conflicts(values)
    assert not any(inside(edge, target) for edge in conflicts)
    refine(len(values), sorted(e for e in conflicts if e.bit_count() == 4), target, 3, observed)
    assert observed == {(r, yes) for r in range(1, 6) for yes in (True, False)}
    print(f"All ten decision branches exercised across {runs + 1} refinement runs.")


def check_after_deletion():
    n = 12
    conflicts = sorted(sidon_conflicts(range(1, n + 1)))
    quadruples = [edge for edge in conflicts if edge.bit_count() == 4]
    optimum = [0] * (1 << n)
    templates = set()
    for retained in range(1 << n):
        collision = next((edge for edge in conflicts if inside(edge, retained)), None)
        if collision is None:
            optimum[retained] = retained.bit_count()
            fixed, vertices, graph = refine(n, quadruples, retained, 3, set())
            templates.add((fixed, vertices, tuple(sorted(graph))))
        else:
            optimum[retained] = max(optimum[retained ^ v] for v in bits(collision))
    bound = [0] * (1 << n)
    for fixed, vertices, graph in templates:
        alpha = graph_independence(n, graph)
        core = small_core(vertices, alpha)
        for retained in range(1 << n):
            deleted_outside_core = (vertices & ~core & ~retained).bit_count()
            upper = (fixed & retained).bit_count() + alpha[vertices] - deleted_outside_core
            bound[retained] = max(bound[retained], upper)
    assert all(actual <= upper for actual, upper in zip(optimum, bound))
    print(f"All 4096 survivor masks in [1,12] satisfy the bound from {len(templates)} graphs.")


if __name__ == "__main__":
    check_constants(96, Q(1, 100), 10**14)
    check_constants(3600, Q(1, 1001), 10**5)
    check_sharper_threshold()
    check_difference_counts()
    check_graph_cores()
    check_refinements()
    check_after_deletion()
