"""Exact checks for the greedy loss bound and the squared-marginal obstruction.

Run with python3 -B check_reduce.py. Only the standard library is needed.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "greedy"))
from check_greedy import adjacency, greedy, independent_table, marginals


def square(coefficients):
    result = [0] * (2 * len(coefficients) - 1)
    for i, left in enumerate(coefficients):
        for j, right in enumerate(coefficients):
            result[i + j] += left * right
    return result


def sum_of_squares(counts):
    return list(map(sum, zip(*(square(row) for row in counts))))


def size_coefficients(sizes, n):
    coefficients = [0] * (n + 1)
    for subset, size in enumerate(sizes):
        coefficients[subset.bit_count()] += size
    return coefficients


def triangle_count(adj):
    return sum(1 for u, v, w in combinations(range(len(adj)), 3)
               if adj[u] & (1 << v) and adj[u] & (1 << w) and adj[v] & (1 << w))


def check_small_graphs():
    graphs = regular = fibre_splits = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for edge_mask in range(1 << len(pairs)):
            edges = [edge for i, edge in enumerate(pairs) if edge_mask & (1 << i)]
            adj = adjacency(n, edges)
            # Every ordered graph is represented with its order relabelled 0,...,n-1.
            wedges = [(1 << v) | (1 << x) | (1 << y)
                      for v, x, y in combinations(range(n), 3)
                      if adj[v] & (1 << x) and adj[v] & (1 << y) and not (adj[x] & (1 << y))]
            stable = [s for s, valid in enumerate(independent_table(n, adj)) if valid]
            sizes = [max(s.bit_count() for s in stable if (s & retained) == s)
                     for retained in range(1 << n)]
            rule = [greedy(retained, range(n), adj) for retained in range(1 << n)]
            for retained, chosen in enumerate(rule):
                loss = sizes[retained] - chosen.bit_count()
                witnesses = sum((triple & retained) == triple for triple in wedges)
                assert 0 <= loss <= witnesses
                if retained.bit_count() <= 3:
                    assert loss == witnesses
            graphs += 1

            # Two nonempty fibres separated by a cut in label order.
            for cut in range(1, n):
                left = (1 << cut) - 1
                right = (1 << n) - 1 - left
                if any(adj[v] & right for v in range(cut)):
                    continue
                for retained, chosen in enumerate(rule):
                    occupied = int(bool(retained & left)) + int(bool(retained & right))
                    assert occupied <= chosen.bit_count() <= sizes[retained]
                    assert sizes[retained] <= occupied + sizes[-1] - 2
                fibre_splits += 1

            degrees = {neighbours.bit_count() for neighbours in adj}
            if len(degrees) == 1 and n >= 3:
                d, = degrees
                mu_squared = square(size_coefficients(sizes, n))
                greedy_squared = sum_of_squares(marginals(n, rule))
                gap = [a - n * b for a, b in zip(mu_squared, greedy_squared)]
                h = Fraction(n * d * (d - 2), 4) - 2 * triangle_count(adj)
                assert gap[:4] == [0] * 4 and gap[4] == n * h
                regular += 1
    assert graphs == 1099
    print(f"Ordered wedge bound: all retained sets of {graphs} labelled graphs on 1..5 vertices.")
    print(f"Occupied-fibre bounds: all retained sets for {fibre_splits} partitions without cross edges.")
    print(f"Degree-four coefficient: {regular} regular labelled graphs on 3..5 vertices.")


def bipartite_blowup(t):
    n = 6 * t
    return adjacency(n, [(u, v) for u, v in combinations(range(n), 2)
                         if u // t == v // t or u // (3 * t) != v // (3 * t)])


def check_k33():
    adj = bipartite_blowup(1)
    n = len(adj)
    sizes = [max((s & 7).bit_count(), (s >> 3).bit_count()) for s in range(1 << n)]
    mu = size_coefficients(sizes, n)
    assert mu == [0, 6, 21, 42, 36, 18, 3]

    def order_statistics(order):
        rule = [greedy(s, order, adj) for s in range(1 << n)]
        size = size_coefficients([chosen.bit_count() for chosen in rule], n)
        return size, sum_of_squares(marginals(n, rule))

    _, block = order_statistics(range(n))
    alternating, _ = order_statistics((0, 3, 1, 4, 2, 5))
    assert [a - b for a, b in zip(mu, alternating)] == [0, 0, 0, 5, 2, 2, 0]
    for order in permutations(range(n)):
        size, candidate = order_statistics(order)
        assert all(a >= b for a, b in zip(alternating, size)), order
        assert all(a >= b for a, b in zip(block, candidate)), order

    gap = [a - n * b for a, b in zip(square(mu), block)]
    polynomial = [3, -4, -34, -80, -94, -68, -30, -8, -1]
    assert gap == [0] * 4 + [9 * c for c in polynomial]

    def evaluate(coefficients, z):
        return sum(c * z**k for k, c in enumerate(coefficients))

    assert evaluate(polynomial, Fraction(1, 5)) == Fraction(10084, 390625)
    assert evaluate(polynomial, Fraction(1, 4)) < 0
    z = Fraction(1, 5)  # q = 1/6
    expected = evaluate(mu, z) / (1 + z)**n
    best = evaluate(block, z) / (1 + z)**(2 * n)
    assert expected == Fraction(6353, 7776)
    assert best == Fraction(62281, 559872)
    assert expected**2 - n * best == Fraction(2521, 60466176)
    print("K3,3: 720 orders, 64 retained sets. Block order maximizes the squared-marginal sum.")
    print("An alternating order maximizes mean size; loss coefficients at sizes 3, 4, 5 are 5, 2, 2.")
    print(f"q=1/6: E alpha = {expected}, max sum g_v^2 = {best}, gap = {expected**2 - n * best}.")

    all_private = (1 - Fraction(5, 6)**100)**n
    assert all_private > 1 - Fraction(1, 10**6)
    assert all_private**2 * expected**2 > n * best
    print("K3,3 with six private 100-cliques: success probability above 0.999999 and strict separation.")

    # One batch of the mixed-fibre construction at r=47, a=8, t=1.
    q = Fraction(1, 192)
    z = q / (1 - q)
    copy_mean = evaluate(mu, z) / (1 + z)**n
    copy_best = evaluate(block, z) / (1 + z)**(2 * n)
    loss_bound = n * q**3 / 16
    assert copy_mean > loss_bound and (copy_mean - loss_bound)**2 >= n * copy_best

    modulus = 47**2 + 47 + 1
    target_squared = q * (192 * modulus) / 2
    occupied = 1 - (1 - q)**192
    mean = 42 * occupied + copy_mean
    expected_sites = q * (42 * 192 + n)
    full_independence = 42 + max(sizes)
    assert occupied > Fraction(1, 2)
    assert mean**2 < target_squared < min(expected_sites**2, full_independence**2)
    print("At r=47 and q=1/192 both elementary sizes exceed the target and the mean is below it.")


def check_private_cliques():
    # An edge with a private two-vertex clique at each of its endpoints.
    original = adjacency(2, [(0, 1)])
    blocks = ((0, 2, 3), (1, 4, 5))
    edges = [(0, 1)] + [edge for block in blocks for edge in combinations(block, 2)]
    extended = adjacency(6, edges)
    stable = independent_table(6, extended)
    for retained in range(1 << 6):
        if not (retained & 0b001100 and retained & 0b110000):
            continue
        available = [s for s, valid in enumerate(stable) if valid and (s & retained) == s]
        maximal = [s for s in available if all(s == other or s & other != s for other in available)]
        assert all(s.bit_count() == 2 for s in maximal)
        assert {s & 3 for s in maximal} == {s for s in available if s < 4}

    for order in permutations(range(6)):
        original_order = [v for v in order if v < 2]
        for private in range(0, 1 << 6, 4):
            eligible = []
            for v in original_order:
                if all(order.index(u) > order.index(v) or not private & (1 << u)
                       for u in blocks[v][1:]):
                    eligible.append(v)
            appended = eligible + [v for v in original_order if v not in eligible]
            for retained in range(4):
                chosen = greedy(retained | private, order, extended) & 3
                assert chosen == greedy(retained, eligible, original)
                assert not chosen & ~greedy(retained, appended, original)
    print("Private-clique extension and priority comparison on two triangles joined by an edge, "
          "with all 720 orders and 64 retained sets.")


def check_clique_substitution():
    # Vertex 0 of a four-cycle is doubled. Vertices 0,1 in the lift are its clique.
    quotient = adjacency(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    fibre = (0, 0, 1, 2, 3)
    edges = [(u, v) for u, v in combinations(range(5), 2)
             if fibre[u] == fibre[v] or quotient[fibre[u]] & (1 << fibre[v])]
    lift = adjacency(5, edges)
    for order in permutations(range(5)):
        for retained in range(1 << 5):
            # On occupied cliques the sampled representative is the first retained site.
            # An empty clique can use any dummy, so check both dummies of the doubleton.
            available = [v for v in order if fibre[v] == 0 and retained & (1 << v)]
            occupied = sum(1 << j for j in {fibre[v] for v in range(5) if retained & (1 << v)})
            chosen = greedy(retained, order, lift)
            projected = sum(1 << fibre[v] for v in range(5) if chosen & (1 << v))
            for representative in available[:1] or (0, 1):
                quotient_order = [fibre[v] for v in order if fibre[v] != 0 or v == representative]
                assert greedy(occupied, quotient_order, quotient) == projected
    print("Clique substitution on C4 with one doubled vertex: all 120 orders and 32 retained sets.")


def check_blowups():
    for t in range(1, 7):
        adj = bipartite_blowup(t)
        n = len(adj)
        d = 4 * t - 1
        assert all(row.bit_count() == d for row in adj)
        triangles = triangle_count(adj)
        assert triangles == t * (t - 1) * (10 * t - 2)
        h = Fraction(n * d * (d - 2), 4) - 2 * triangles
        assert h / n == Fraction(2 * t**2, 3) + Fraction(1, 12)
    # Exact product law on all 4096 retained sets, including interleaved fibre orders.
    t = 2
    adj = bipartite_blowup(t)
    n = len(adj)
    q = Fraction(1, 192 * t)
    probabilities = [q**k * (1 - q)**(n - k) for k in range(n + 1)]
    sizes = []
    for s in range(1 << n):
        occupied = [int(bool(s & (3 << (2 * i)))) for i in range(6)]
        sizes.append(max(sum(occupied[:3]), sum(occupied[3:])))
    mu = sum(c * mass for c, mass in zip(size_coefficients(sizes, n), probabilities))
    p = 1 - (1 - q)**t
    absent = 1 - p
    optimal_loss = 5 * p**3 * absent**3 + 2 * p**4 * absent**2 + 2 * p**5 * absent
    alternating = [v for j in (0, 3, 1, 4, 2, 5) for v in range(t * j, t * (j + 1))]
    orders = [sorted(range(n), key=lambda v: (stride * v) % n) for stride in (1, 5, 7)]
    for order in [*orders, alternating]:
        rule = [greedy(s, order, adj) for s in range(1 << n)]
        probs = [sum(c * mass for c, mass in zip(row, probabilities))
                 for row in marginals(n, rule)]
        assert mu**2 / n - sum(prob**2 for prob in probs) >= n * t**2 * q**4 / 8
        assert mu - sum(probs) >= optimal_loss
        if order == alternating:
            assert mu - sum(probs) == optimal_loss
    print("Blow-ups: counts for t=1..6, separation for four t=2 orders, exact optimum at t=2.")


def check_packing():
    singer = run_path(str(Path(__file__).resolve().parents[2] / "check.py"))
    modulus, residues = singer["singer"](5)
    assert modulus == 31 and len(residues) == 6 and singer["is_sidon_mod"](residues, modulus)
    reps = [(residue - 1) % modulus + 1 for residue in residues]
    fibres = [(a, a + modulus) for a in reps]
    sites = {vertex for fibre in fibres for vertex in fibre}
    checked = 0
    for choices in product((-1, 0, 1), repeat=len(fibres)):
        seed = {fibre[i] for fibre, i in zip(fibres, choices) if i >= 0}
        internal = [abs(a - b) for a, b in combinations(seed, 2)]
        assert len(set(internal)) == len(internal)
        cross = Counter()
        discarded = 0
        for a in seed:
            for b in sites - seed:
                distance = abs(a - b)
                if distance % modulus == 0:
                    discarded += 1
                else:
                    cross[distance] += 1
        assert discarded == len(seed)
        assert set(internal).isdisjoint(cross) and max(cross.values(), default=0) <= 2
        checked += 1
    assert checked == 729
    print(f"Singer fibres modulo {modulus}, t=2: distance packing for all {checked} partial transversals.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this checker with assertions enabled.")
    check_small_graphs()
    check_k33()
    check_private_cliques()
    check_clique_substitution()
    check_blowups()
    check_packing()
