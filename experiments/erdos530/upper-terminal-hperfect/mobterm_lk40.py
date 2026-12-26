"""MOBTERM_LK40 (Erdős #530, BOUND P9cd, t-7358de04ec): no split-certified T with |T| <= 18 near LK33's transversal.

H is LK7's L=11 host (mobterm_lk7.build, unchanged), T' the 22-site transversal of MOBTERM_LK33.
A graph is split-certified if splitting at empty, one-vertex or edge cutsets reduces it to pieces that are bipartite
after deleting at most one vertex.  The property passes to induced subgraphs (MOBTERM_LK40.md section 1).
  1. `certified` decides the property completely; it is compared with a brute force that tries every cutset.
  2. Every stored vertex set W is decided: H[W] is NOT split-certified.  So T must meet W whenever H-T is certified.
  3. For every A in T' and every site x: if |(T' - A) + x| <= 18, a stored W misses it.
  4. The odd cycle transversals T'' with |T''| <= 22, |T'' - T'| <= 1 and their subsets R are counted.
No solver is called.  Run: python3 -IB mobterm_lk40.py > mobterm_lk40.log (timing on stderr).
"""
import json
import random
import resource
import sys
import time
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from multiprocessing import get_context
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import mobterm_lk7 as lk7       # noqa: E402
import mobterm_lk9 as lk9       # noqa: E402
import mobterm_lk11 as lk11     # noqa: E402
import mobterm_lk24 as lk24     # noqa: E402
import mobterm_lk33 as lk33     # noqa: E402

GOAL = 18
NPROC = 4
G = {}                          # nb, fam: set in main, inherited by the forked workers


def odd_cycle(V, nb):
    """The vertex set of an odd cycle of nb[V], or None if it is bipartite."""
    col, par, dep = {}, {}, {}
    for r in sorted(V):
        if r in col:
            continue
        col[r], par[r], dep[r] = 0, None, 0
        q = [r]
        for u in q:
            for v in sorted(nb[u] & V):
                if v not in col:
                    col[v], par[v], dep[v] = 1 - col[u], u, dep[u] + 1
                    q.append(v)
                elif col[v] == col[u]:
                    a, b, c = u, v, {u, v}
                    while a != b:
                        if dep[a] >= dep[b]:
                            a = par[a]
                        else:
                            b = par[b]
                        c |= {a, b}
                    assert len(c) % 2 == 1
                    return c
    return None


def hitters(V, nb):
    """All x in V with nb[V - x] bipartite (V itself if nb[V] is bipartite)."""
    c = odd_cycle(V, nb)
    if c is None:
        return set(V)
    good, left = set(), set(c)              # a hitter lies on every odd cycle
    while left:
        x = min(left)
        left.discard(x)
        o = odd_cycle(V - {x}, nb)
        if o is None:
            good.add(x)
        else:
            left &= o
    return good


def cut_vertices(V, nb):
    """Articulation vertices of the connected graph nb[V] (iterative low-point search)."""
    r = min(V)
    num, low, art, kids = {r: 0}, {r: 0}, set(), 0
    st = [(r, None, iter(nb[r] & V))]
    while st:
        u, p, it = st[-1]
        for v in it:
            if v == p:
                continue
            if v in num:
                low[u] = min(low[u], num[v])
            else:
                num[v] = low[v] = len(num)
                st.append((v, u, iter(nb[v] & V)))
                break
        else:
            st.pop()
            if p is not None:
                low[p] = min(low[p], low[u])
                if p == r:
                    kids += 1
                elif low[u] >= num[p]:
                    art.add(p)
    assert len(num) == len(V)
    return art | ({r} if kids > 1 else set())


def certified(V, nb):
    """Complete decision: is nb[V] split-certified?  Blocks first, then edge cutsets until none is left."""
    todo = [{u for e in B for u in e} for B in lk9.blocks(set(V), {u: nb[u] & V for u in V})]
    while todo:
        P = todo.pop()
        if len(P) < 3 or hitters(P, nb):
            continue
        cut = None
        for u in sorted(P):                 # in a 2-connected graph both ends of an edge cutset have degree >= 3
            if len(nb[u] & P) >= 3:
                w = cut_vertices(P - {u}, nb) & nb[u]
                if w:
                    cut = {u, min(w)}
                    break
        if cut is None:
            return False
        comps = lk24.components({u: nb[u] & P for u in P}, cut)
        assert len(comps) > 1
        todo += [C | cut for C in comps]
    return True


def brute(n, edges):
    """The definition: some sequence of cutsets (empty, a vertex, an edge) reaches pieces with at most one apex."""
    nb = {u: set() for u in range(n)}
    for u, v in edges:
        nb[u].add(v)
        nb[v].add(u)

    def bip(V):
        first, rest = min(V, default=None), sorted(V)[1:]
        return first is None or any(
            all((u in side) != (v in side) for u, v in edges if u in V and v in V)
            for r in range(len(rest) + 1) for side in map(set, combinations(rest, r)))

    @lru_cache(None)
    def ok(V):
        if bip(V) or any(bip(V - {x}) for x in V):
            return True
        for K in [()] + [(x,) for x in V] + [e for e in edges if set(e) <= V]:
            cs = lk24.components({u: nb[u] & V for u in V}, set(K))
            if len(cs) > 1 and all(ok(frozenset(c | set(K))) for c in cs):
                return True
        return False

    return ok(frozenset(range(n))), nb


def compare():
    rng, seen = random.Random(530), Counter()
    for i in range(1500):
        n = rng.randint(5, 8)
        p = rng.choice([0.35, 0.45, 0.55, 0.65])
        edges = [e for e in combinations(range(n), 2) if rng.random() < p]
        if i % 3:                           # two random graphs glued along the edge 01, so that edge cutsets occur
            k = rng.randint(4, 6)
            edges = sorted({(0, 1)} | {e for e in combinations(range(k), 2) if rng.random() < 0.75}
                           | {e for e in combinations([0, 1] + list(range(k, 8)), 2) if rng.random() < 0.75})
            n = 8
        b, nb = brute(n, edges)
        assert certified(set(range(n)), nb) == b
        whole = any(not odd_cycle(set(range(n)) - {x}, nb) for x in range(n))
        seen[b, whole] += 1
    print(f"1. decision routine = brute force on {sum(seen.values())} random graphs (5-8 vertices): "
          f"{seen[True, True]} with one apex, {seen[True, False]} certified only after splitting, "
          f"{seen[False, False]} not certified")
    assert min(seen[True, True], seen[True, False], seen[False, False]) >= 50


def rejected(i):
    return not certified(set(G["fam"][i]), G["nb"])


def main():
    t0 = time.monotonic()
    tick = lambda s: print(f"   [{time.monotonic() - t0:.0f} s] {s}", file=sys.stderr, flush=True)
    compare()
    tick("compared")
    *_, X, E, S, nb = lk7.build()
    old = set(lk11.T_H)
    T1 = sorted((old - lk33.MOVES.keys()) | set(lk33.MOVES.values()))
    assert len(X) == 2473 and len(E) + len(S) == 2770 and len(T1) == 22 and set(T1) <= X
    assert odd_cycle(X - set(T1), nb) is None
    print(f"H: {len(X)} sites, {len(E) + len(S)} edges; T' = {T1}")
    assert certified(X - (set(T1) - lk33.APICES), nb)
    print("   control: LK33's 19-site T is split-certified by this routine")
    tick("built H")

    fam = [frozenset(W) for W in json.loads((HERE / "mobterm_lk40.json").read_text())]
    assert len(set(fam)) == len(fam) and all(W <= X for W in fam)
    G.update(nb=nb, fam=fam)
    with get_context("fork").Pool(NPROC) as pool:
        res = pool.map(rejected, range(len(fam)), chunksize=4)
    assert all(res)
    sizes = sorted(map(len, fam))
    print(f"2. {len(fam)} vertex sets W ({sizes[0]} to {sizes[-1]} sites): H[W] is not split-certified, "
          "complete decision for each")
    tick("decided the family")

    # 3. T = (T' - A) + x misses W iff W & T' <= A and x is not in W.
    pos = {t: i for i, t in enumerate(T1)}
    rows = [(sum(1 << pos[v] for v in W if v in pos), W - pos.keys()) for W in fam]
    n4 = n5 = 0
    for A in combinations(range(22), 4):
        m = sum(1 << i for i in A)
        assert any(not a & ~m for a, _ in rows)
        n4 += 1
    for A in combinations(range(22), 5):
        m, common = sum(1 << i for i in A), None
        for a, out in rows:
            if not a & ~m:
                common = out if common is None else common & out
                if not common:
                    break
        assert common is not None and not common, A
        n5 += 1
    assert (n4, n5) == (comb(22, 4), comb(22, 5))
    outside = len(X) - 22
    print(f"3. T' - A, |A| = 4: all {n4} sets rejected.  (T' - A) + x, |A| = 5, x outside T': "
          f"all {n5} x {outside} = {n5 * outside} sets rejected")
    tick("covered")

    # 4. The transversals T'' = T' - D or (T' - D) + x with |T''| <= 22.
    base = X - set(T1)
    new = {}
    for d in range(1, 4):
        for D in combinations(T1, d):
            if any(D[:i] + D[i + 1:] not in new for i in range(d) if d > 1):
                continue
            h = hitters(base | set(D), nb) - set(T1)
            if h:
                new[D] = h
    assert not any(len(D) == 3 for D in new)
    assert all(odd_cycle(base | {a}, nb) for a in T1)           # no proper subset of T' is a transversal
    count = Counter({22: 1})
    for D, h in new.items():
        count[23 - len(D)] += len(h)
    tested = sum(c * comb(s, s - GOAL) for s, c in count.items())
    print(f"4. transversals T'' with |T''| <= 22 and |T'' - T'| <= 1: {sum(count.values())} "
          f"(by size {dict(sorted(count.items()))}); sets R with |T'' - R| = {GOAL}: {tested}, all rejected by 3")
    tick("counted")
    print(f"RESULT: no split-certified T with |T| <= {GOAL} has the form T'' - R")
    rss = [resource.getrusage(w).ru_maxrss for w in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN)]
    print(f"time {time.monotonic() - t0:.0f} s, peak RSS {rss[0]} KiB (largest worker {rss[1]} KiB)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
