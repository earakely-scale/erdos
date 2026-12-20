"""odd_antiholes_conn(U, adj, k): the same list as census.odd_antiholes(U, adj, k), in the same order, without the
C(|pool|, k) loop.

census.odd_antiholes tests every k-subset of pool = {v in U : deg_U(v) >= k-3} (in itertools.combinations order) and
keeps S iff every v in S has exactly k-3 neighbours in S and the complement of G[S] is one k-cycle, i.e. G[S] is an
induced antihole C̄_k. For k >= 5, C̄_k is connected: two
vertices non-adjacent in G[S] are consecutive on the complement cycle, and some third vertex of the cycle is consecutive
to neither of them (k >= 5), so it is adjacent to both. So every kept S is a connected k-subset of G[pool]. This module
enumerates exactly the connected k-subsets of G[pool] (ESU, Wernicke 2006: each once, from its minimum vertex), applies
census's own test to each (census.odd_antiholes(S, adj, k) with U = S: its pool is then the vertices of S with
deg_S >= k-3, a superset of what the exact-degree test keeps, and its only k-subset is S), and returns the hits sorted
by their sorted tuples, which is the combinations order census returns them in.

census.odd_antiholes on the 108-vertex degree-4 pool of block 8 (10/6/final, final L=5 table final) is
C(108, 7) = 27,883,218,168 subsets per call; this is the stage that did not finish there. `selftest` checks equality
against census.odd_antiholes on random graphs with planted antiholes."""
import sys
from pathlib import Path
from random import Random
T = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(T), str(T.parents[1] / "terminal-census")]
import census
_census_odd_antiholes = census.odd_antiholes


def connected_subsets(pool, adj, k):
    pool = set(pool)
    nb = {v: adj[v] & pool for v in pool}

    def ext(sub, subnb, extset, v):
        if len(sub) == k:
            yield tuple(sorted(sub)); return
        extset = set(extset)
        while extset:
            w = min(extset); extset.discard(w)
            new = {u for u in nb[w] if u > v and u not in sub and u not in subnb}
            yield from ext(sub | {w}, subnb | nb[w] | {w}, extset | new, v)

    for v in sorted(pool):
        yield from ext({v}, nb[v] | {v}, {u for u in nb[v] if u > v}, v)


def odd_antiholes_conn(U, adj, k):
    assert k >= 5
    pool = sorted(v for v in U if len(adj[v] & U) >= k - 3)
    hits = set()
    for S in connected_subsets(pool, adj, k):
        if _census_odd_antiholes(set(S), adj, k):
            hits.add(S)
    return [frozenset(S) for S in sorted(hits)]


def selftest():
    rng, n_cases, n_hits = Random("block8-antiholes"), 0, 0
    for case in range(400):
        n = rng.randint(7, 15)
        p = rng.choice((0.2, 0.35, 0.5, 0.65, 0.8))
        adj = {v: set() for v in range(n)}
        for a in range(n):
            for b in range(a + 1, n):
                if rng.random() < p: adj[a].add(b); adj[b].add(a)
        if case % 2:                          # plant an antihole C̄_k on a random k-subset
            k = rng.choice([x for x in (7, 9) if x <= n])
            S = rng.sample(range(n), k)
            for i in range(k):
                for j in range(i + 1, k):
                    a, b = S[i], S[j]
                    if (j - i) % k in (1, k - 1): adj[a].discard(b); adj[b].discard(a)
                    else: adj[a].add(b); adj[b].add(a)
        U = set(rng.sample(range(n), rng.randint(n - 2, n)))
        for k in (5, 7, 9):
            if k > len(U): continue
            a, b = _census_odd_antiholes(U, adj, k), odd_antiholes_conn(U, adj, k)
            assert a == b, (case, k, a, b)
            n_cases += 1; n_hits += len(a)
    print(f"selftest: odd_antiholes_conn == census.odd_antiholes (same list, same order) on {n_cases} (graph, k) cases, "
          f"{n_hits} antiholes found in total")


if __name__ == "__main__":
    selftest()
