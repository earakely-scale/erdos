#!/usr/bin/env python3
"""Exact checks for LARGE_LEAF.md (Erdos #530, P9el). Standard library, integers only.

Usage: python3 -IB large_leaf_check.py | cmp - large_leaf_check.log
"""
import random
from collections import Counter, defaultdict
from itertools import combinations

if not __debug__:
    raise SystemExit("assertions are required: do not use -O")


def c2(x):
    return x * (x - 1) // 2


def labels(x, y):
    return ("s", x + y), ("d", abs(x - y))


def analyse(U, adj, M):
    """Check every finite inequality of the note on one (U, G); return the counts."""
    U = sorted(U)
    n = len(U)
    assert 1 <= U[0] and U[-1] <= M and len(set(U)) == n
    S = set(U)
    r, e = Counter(), Counter()
    bysum = defaultdict(list)
    for x, y in combinations(U, 2):
        edge = y in adj[x]
        if not edge:
            assert x not in adj[y]
        bysum[x + y].append((x, y))
        for lab in labels(x, y):
            r[lab] += 1
            e[lab] += edge
    # four-sets, listed once each by their equal-sum pairing
    N4 = Q = 0
    load = Counter()
    for prs in bysum.values():
        for (a, b), (c, d) in combinations(prs, 2):
            N4 += 1
            four = [(p, q) for p, q in combinations((a, b, c, d), 2) if q in adj[p]]
            Q += not four
            for p, q in four:
                load[min(p, q), max(p, q)] += 1
    if n <= 13:  # independent enumeration
        full = free = 0
        for A in combinations(U, 4):
            if A[0] + A[3] == A[1] + A[2]:
                full += 1
                free += all(q not in adj[p] for p, q in combinations(A, 2))
        assert (full, free) == (N4, Q)
    A3 = sum(1 for x, y in combinations(U, 2) if (x + y) % 2 == 0 and (x + y) // 2 in S)
    C = c2(n)
    # Lemma 2: the two exact identities and the two lower bounds
    assert N4 == sum(c2(v) for k, v in r.items() if k[0] == "s")
    assert 2 * N4 + A3 == sum(c2(v) for k, v in r.items() if k[0] == "d")
    assert A3 <= (n - 1) ** 2 // 4 and A3 <= n + N4
    assert 2 * (2 * M - 3) * N4 >= C * C - (2 * M - 3) * C
    assert 8 * (M - 1) * N4 >= 2 * C * C - 2 * (M - 1) * C - (M - 1) * (n - 1) ** 2
    # Lemma 2': windows of length w
    for w in {2, 3, max(2, n // 2), max(2, M // 7), max(2, M // 2), M}:
        T = sum((w - k[1]) * v for k, v in r.items() if k[0] == "d" and k[1] < w)
        assert 2 * (M + w - 1) * T >= (w * n) ** 2 - (M + w - 1) * w * n
        assert (3 * N4 + n) * 2 * w * (w - 1) ** 2 >= T * (2 * T - w * (w - 1))
    # Lemma 3: four-sets with an edge, by edges and by labels
    E = sum(len(adj[x]) for x in U) // 2
    assert sum(e.values()) == 2 * E
    assert N4 - Q <= sum(load.values())
    cover = sum(e[k] * r[k] - c2(e[k] + 1) for k in r)
    assert N4 - Q <= cover <= sum(e[k] * r[k] for k in r)
    # Theorem 4: finite form
    sq = sum(v * v for v in e.values())
    h = max(r[k] - e[k] for k in r)
    assert sq >= 2 * (N4 - Q) - 2 * h * 2 * E + 2 * E
    assert 2 * sq <= 3 * n * E
    bad2 = 0
    if E:
        delta = max(len(adj[x]) for x in U)
        L = delta + 1
        pop = {k for k, v in e.items() if v and 2 * n * L * v >= sq}
        assert 2 * sum(e[k] ** 2 for k in pop) >= sq
        assert len(pop) * sq <= 2 * n * n * L * L
        # Theorem 5: nonadjacent pairs at one, two or three popular steps
        P = {x: [y for y in adj[x] if any(l in pop for l in labels(x, y))] for x in U}
        assert sum(r[k] - e[k] for k in pop) <= len(pop) * h
        steps = {x: {x} for x in U}
        for j in (1, 2, 3):
            steps = {x: {z for y in steps[x] for z in P[y]} for x in U}
            far = sum(1 for x in U for z in steps[x] if z > x and z not in adj[x])
            assert far <= (2 * len(pop)) ** j * h
            if j == 2:
                bad2 = far
    return dict(n=n, N4=N4, Q=Q, E=E, sq=sq, h=h, bad2=bad2)


def graph(U, edges):
    adj = {x: set() for x in U}
    for x, y in edges:
        if x != y:
            adj[x].add(y)
            adj[y].add(x)
    return adj


def random_edges(rng, U, p):
    return [(x, y) for x, y in combinations(sorted(U), 2) if rng.random() < p]


def label_edges(rng, U, k):
    """All pairs whose sum or difference is one of k random labels."""
    prs = list(combinations(sorted(U), 2))
    chosen = {rng.choice(labels(*rng.choice(prs))) for _ in range(k)}
    return [(x, y) for x, y in prs if any(l in chosen for l in labels(x, y))]


def is_prime(p):
    return p > 1 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def blocks(v, p, g=1):
    """v translates of {0, g, ..., (p-1)g} at Erdos-Turan positions; every block a clique."""
    P = max(v, 3)
    while not is_prime(P):
        P += 1
    R = 2 * p * g
    V = [1 + R * (2 * P * i + i * i % P) for i in range(v)]
    U = [x + g * j for x in V for j in range(p)]
    return U, [(x + g * i, x + g * j) for x in V for i, j in combinations(range(p), 2)]


def part_a():
    rng = random.Random(530)
    tally = Counter()
    ratio = 0
    for t in range(600):
        kind = ("random", "interval", "blocks", "damaged blocks", "progressions")[t % 5]
        if kind in ("random", "interval"):
            n = rng.randint(4, 34)
            M = n if kind == "interval" else rng.randint(n, 12 * n)
            U = rng.sample(range(1, M + 1), n)
        elif kind == "progressions":
            a, b, g = rng.randint(2, 6), rng.randint(2, 6), rng.randint(1, 40)
            U = list({1 + i + g * j for i in range(a) for j in range(b)} | {rng.randint(1, 300)})
            if len(U) < 4:
                U = [1, 2, 3, 4]
            M = max(U) + rng.randint(0, 9)
        else:
            U, edges = blocks(rng.randint(2, 7), rng.randint(2, 6), rng.randint(1, 5))
            M = max(U)
        if kind == "damaged blocks":
            edges = [x for x in edges if rng.random() < 0.8] + random_edges(rng, U, 0.03)
        elif kind != "blocks":
            edges = (random_edges(rng, U, rng.choice((0, 0.05, 0.2, 0.6))) if t % 2
                     else label_edges(rng, U, rng.randint(1, 5)))
        res = analyse(U, graph(U, edges), M)
        if kind == "blocks":
            assert res["Q"] == 0
        tally[kind] += 1
        tally["four-sets"] += res["N4"]
        tally["edge-free"] += res["Q"]
    print("A. seeded pairs (U, G), every finite inequality of sections 2 to 5 holds:")
    for k, v in tally.items():
        print(f"   {k}: {v}")


def part_b():
    print("B. the clique host of section 6, L = 2p:")
    for v, p in ((8, 24), (12, 24), (6, 36)):
        U, edges = blocks(v, p)
        n, L = v * p, 2 * p
        r, e = Counter(), Counter()
        inside = set(edges)
        for x, y in combinations(U, 2):
            for lab in labels(x, y):
                r[lab] += 1
                e[lab] += (x, y) in inside
        assert all(e["d", d] == (p - d) * v for d in range(1, p))
        assert max(r[k] - e[k] for k in r) <= p
        sq = sum(w * w for w in e.values())
        pop = [d for d in range(1, p) if 2 * n * L * e["d", d] >= sq]
        J = max(pop)
        assert pop == list(range(1, J + 1)) and 12 * (J + 2) >= 11 * p and 12 * (J - 1) <= 11 * p
        assert not any(2 * n * L * w >= sq for k, w in e.items() if k[0] == "s")
        assert J < p - 1
        # most sites of one block that induce a union of cliques for |x-y| <= J: section 6
        kept = max(J + 1, p - J)
        print(f"   v={v} p={p} n={n} largest site {max(U)}: popular differences 1..{J} of {p - 1}, "
              f"at least {p - kept} of {p} deletions per block")
    # the two cases against brute force on one small block
    for p in range(3, 12):
        for J in range(1, p):
            best = 0
            for mask in range(1 << p):
                R = [i for i in range(p) if mask >> i & 1]
                if len(R) > best and not any(
                        b - a <= J and c - b <= J and c - a > J for a, b, c in combinations(R, 3)):
                    best = len(R)
            if 2 * J >= p - 1:
                assert best == max(J + 1, p - J) == J + 1
    print("   J + 1 sites kept = brute force for p <= 11, J >= (p-1)/2")


def part_c():
    # negative controls: dropping the edge term, or the factor-2 form with h = 0, must fail
    U, edges = list(range(1, 13)), []
    res = analyse(U, graph(U, [(1, 2)]), 12)
    assert res["N4"] - res["Q"] > 0 and res["sq"] < 2 * (res["N4"] - res["Q"])
    print("C. control: on [1,12] with one edge, sum e^2 =", res["sq"], "is below 2(N4 - Q) =",
          2 * (res["N4"] - res["Q"]), "so the nonedge term of Theorem 4 is needed")


part_a()
part_b()
part_c()
print("all assertions passed")
