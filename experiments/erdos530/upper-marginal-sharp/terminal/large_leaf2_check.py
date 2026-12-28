#!/usr/bin/env python3
"""Finite checks for LARGE_LEAF2.md. Run with python3 -ISB, assertions enabled."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import ceil, isqrt
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reach_fastrefine import refine, thresholds

if not __debug__:
    raise SystemExit("enable assertions")


def labels(x, y):
    return ("s", x + y), ("d", abs(x - y))


def by_load(edges, counts, t):
    return {(x, y) for x, y in edges if any(counts[k] >= t for k in labels(x, y))}


def walk_pairs(vertices, layers):
    """Unordered endpoint pairs, allowing either orientation of the walk."""
    reach = {x: {x} for x in vertices}
    for layer in layers:
        adj = defaultdict(set)
        for a, b in layer:
            adj[a].add(b)
            adj[b].add(a)
        reach = {x: {z for y in reach[x] for z in adj[y]} for x in vertices}
    return {(min(x, z), max(x, z)) for x in vertices for z in reach[x] if z != x}


def check(vertices, edges, level, a):
    """Directly count reachable pairs independently of the composite-label bounds."""
    u = sorted(vertices)
    n = len(u)
    assert n >= 2 and len(set(u)) == n and min(u) > 0
    assert all(x < y and x in vertices and y in vertices for x, y in edges)
    delta = max(Counter(x for pair in edges for x in pair).values(), default=0)
    assert 2 * len(edges) <= n * delta and delta < level and a > 0
    e, h = Counter(), Counter()
    sums = defaultdict(list)
    for x, y in combinations(u, 2):
        (e if (x, y) in edges else h).update(labels(x, y))
        sums[x + y].append((x, y))
    cap = max(h.values(), default=0)
    total = free = 0
    for pairs in sums.values():
        for ab, cd in combinations(pairs, 2):
            total += 1
            free += edges.isdisjoint(combinations(sorted(ab + cd), 2))
    t = F(a * n, level**2)
    light = sum(w*w for w in e.values() if w < t)
    square = sum(w*w for w in e.values())
    assert sum(e.values()) == 2 * len(edges)
    assert light <= t * 2 * len(edges) <= t * n * level
    assert square - light >= 2*(total - free) - 4*cap*len(edges) - t*n*level

    # Variable cutoffs apply in the specified order, even if x > z.
    heavy = by_load(edges, e, t)
    for ts in [(t,), (t, t), (t, F(1)), (F(1), t, F(3, 2)), (F(2), t, F(1), t)]:
        layers = []
        product = 1
        bound = F(1)
        for cutoff in ts:
            layers.append(by_load(edges, e, cutoff))
            s = sum(b == "s" and w >= cutoff for (b, _), w in e.items())
            d = sum(b == "d" and w >= cutoff for (b, _), w in e.items())
            assert max(s, d) * cutoff <= len(edges)
            product *= s + 2*d
            bound *= F(3*n*level, 2*cutoff)
        pairs = walk_pairs(u, layers)
        missing = pairs - edges
        delete = {x for x, z in missing}
        assert len(delete) <= len(missing) <= cap * product <= cap * bound
        assert all(x in delete or z in delete or (x, z) in edges for x, z in pairs)
        if ts == (t, t):
            count = len(missing)
            assert 4*t*t*count <= 9*(n*delta)**2*cap
            if cap <= 68*level**2:
                assert a*a*count <= 153*level**8
                assert 2*a*a*count <= 119*level**8
            # Count distinct labels from two sums, two differences or one of each.
            ss = [c for (b, c), w in e.items() if b == "s" and w >= t]
            dd = [c for (b, c), w in e.items() if b == "d" and w >= t]
            out = {("d", abs(x-y)) for group in (ss, dd) for x, y in combinations(group, 2)}
            out.update(("d", x+y) for x in dd for y in dd)
            out.update(("s", x+i*y) for x in ss for y in dd for i in (-1, 1))
            assert all(any(k in out for k in labels(x, y)) for x, y in pairs)
            assert len(out) <= s*(s-1)//2 + d*d + 2*s*d
            assert count <= cap * len(out)
            assert 8*t*t*count <= 7*(n*delta)**2*cap
            closings = (pairs & edges) - heavy
            assert len(closings) <= sum(e[k] for k in out if e[k] < t)
            # Delete one endpoint of each offending pair. Check transitivity
            # using the original loads after restriction.
            cut = delete | {x for x, z in closings}
            keep = set(u) - cut
            kept = {(x, y) for x, y in heavy if x in keep and y in keep}
            assert walk_pairs(keep, [kept, kept]) <= kept
    return cap, total, free, count, heavy, closings


def pattern(level, k, r):
    return [0, *range(k, k+level-2), 2*(k+level)+r]


def span(level, k):
    return 2*(3*k+2*level-1) + 1


def blocks(v, level, k):
    p = max(v, 3)
    while any(p % d == 0 for d in range(2, isqrt(p)+1)):
        p += 1
    starts = [1 + span(level, k)*(2*p*i + i*i % p) for i in range(v)]
    return [[x+y for y in pattern(level, k, i % k)] for i, x in enumerate(starts)]


def clique_edges(rows):
    return {edge for row in rows for edge in combinations(row, 2)}


def seeded():
    rng = Random(53002)
    print("A. Seed 53002, 100 graphs per row")
    print("kind: additive four-sets, edge-free, missing two-step pairs, light closings")
    for kind in ("random", "interval", "labels", "blocks", "damaged"):
        tally = Counter()
        for _ in range(100):
            if kind in ("blocks", "damaged"):
                rows = blocks(rng.randint(2, 6), rng.randint(3, 5), rng.randint(2, 6))
                u = sorted(x for row in rows for x in row)
                edges = clique_edges(rows)
                if kind == "damaged":
                    edges = {p for p in sorted(edges) if rng.randrange(5)}
                    edges.update(p for p in combinations(u, 2) if rng.randrange(30) == 0)
            else:
                n = rng.randint(5, 24)
                m = n if kind == "interval" else rng.randint(n, 6*n)
                u = sorted(rng.sample(range(1, m+1), n))
                if kind == "labels":
                    actual = [k for p in combinations(u, 2) for k in labels(*p)]
                    chosen = set(rng.sample(actual, rng.randint(1, 7)))
                    edges = {p for p in combinations(u, 2) if chosen.intersection(labels(*p))}
                else:
                    density = rng.randrange(9)
                    edges = {p for p in combinations(u, 2) if rng.randrange(10) < density}
            level = 1 + max(Counter(x for p in edges for x in p).values(), default=0)
            # Include integral cutoffs and values immediately above a load.
            cutoff = rng.choice([F(1), F(3, 2), F(2), F(201, 100), F(3)])
            cap, total, free, missing, _, closing = check(
                set(u), edges, level, cutoff*level**2/len(u))
            if kind == "blocks":
                assert free == missing == 0
            tally.update(total=total, free=free, missing=missing, closing=len(closing))
        print(kind, *(tally[key] for key in ("total", "free", "missing", "closing")))
        if kind in ("interval", "labels"):
            assert min(tally["missing"], tally["closing"]) > 0


def small_family():
    print("B. Complete blocks, all pairs enumerated")
    for level, v, a in [(12, 24, F(1)), (14, 32, F(2)), (10, 40, F(1, 2))]:
        k = ceil(2*level/a)
        rows = blocks(v, level, k)
        u = {x for row in rows for x in row}
        cap, _, free, missing, heavy, closing = check(u, clique_edges(rows), level, a)
        assert cap <= level and free == missing == 0
        middles = 0
        for i, row in enumerate(rows):
            x, z = row[0], row[-1]
            assert (x, z) in closing
            assert all((x, y) in heavy for y in row[1:-1])
            for y in row[1:-1]:
                if (x, y) in heavy and (y, z) in heavy:
                    middles += 1
                else:
                    assert y not in row[4:-4] and not 3 <= i % k < k-3
            assert set(combinations(row[1:-1], 2)) <= heavy
        assert middles >= (level-8)*v and v <= len(closing) <= v+36*ceil(F(v, k))
        print(f"L={level} v={v} A={a} k={k} theta={a*v/level} "
              f"middles={middles}/{len(u)} light closings={len(closing)}")


def replay():
    print("C. Small final-table replay, empty target")
    level, v, k = 4, 269, 4
    rows = blocks(v, level, k)
    u = {x for row in rows for x in row}
    live, adj, fixed, pairs, origin, steps, nq = refine(u, set(), level, table="final")
    assert live == u and not fixed and steps == len(pairs)+1
    assert pairs and all(origin[p] == "4no" for p in pairs)
    assert max(map(len, adj.values())) < level
    internal = clique_edges(rows)
    edges = {tuple(sorted(p)) for p in pairs}
    assert edges <= internal
    t4 = thresholds(level, "final")[3]
    counts = Counter(y-x for x, y in internal)
    holes = Counter(y-x for x, y in internal - edges)
    # In this pattern all within-block lengths are distinct, so the rule
    # inserts edges until each length has at most t4 occurrences left.
    assert all(len({y-x for x, y in combinations(row, 2)}) == 6 for row in rows)
    assert all(holes[d] == min(w, t4) for d, w in counts.items())
    assert nq == sum(w*(w-1)//2 for w in counts.values())
    remaining = sum(w*(w-1)//2 for w in holes.values())
    # A=2 gives the chosen k. Also lower the cutoff to exercise heavy walks.
    for a in (F(2), F(1, 8)):
        cap, total, free, _, heavy, _ = check(u, edges, level, a)
        assert (cap, total, free) == (t4, nq, remaining)
        assert heavy == (set() if a == 2 else edges)
    print(f"L={level} v={v} sites={len(live)} four-sets={nq} "
          f"rule-4 No={len(pairs)} edge-free={remaining} max nonedges per label={t4}")


def large_family():
    print("D. Full-scale bounds from parameters, rounded outwards per million sites")
    for level, s, a in [(2048, 3, F(1)), (2**16, 8, F(1, 2)), (2**24, 16, F(1, 4))]:
        m = level**8
        v = s*m//level
        k = ceil(2*level/a)
        t = a*v/level
        r = span(level, k)
        assert 8*r*v*v + r <= m*m
        loss = 16*level**2 + level
        bad = ((r-1)//2)*loss
        assert k >= 7 and v >= k and t > level
        assert ceil(F(v, k)) < t <= min(v, 4*(v//k)) - loss
        assert bad < v and loss <= 68*level**2
        assert s*m * (level-1) * (16*level**2-1) < m*m
        middles = 10**6*(v-bad)*(level-8)//(v*level)
        cut = ceil(F(10**6*(bad*level+v), v*level))
        print(f"L={level} s={s} A={a} k={k} middles >= {middles} deletions <= {cut}")


if __name__ == "__main__":
    seeded()
    small_family()
    replay()
    large_family()
    print("All checks passed.")
