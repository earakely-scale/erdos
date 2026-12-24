"""MOBTERM_LK4: can stored triples rescue L<=11 for the k=11 Moebius core?  Run python3 -B mobterm_lk4.py.

Imports mobterm and mobterm_lk3 (and through them ep2, mobterm_lk) unchanged.  For each level L it builds,
greedily, a set T of triples on X = ep2.embed_mobius(11,11,9,5,5,30,5) such that
  * every triple is edge-free in the induced four-relation graph G[X] (a stored triple never contains an
    edge: add_triple takes it from an active four-set, add_edge drops it);
  * every vertex of X lies in < T3(L) triples and every pair in < T2(L) triples (rules 3 and 2 ineligible);
  * every pair of X lies in < T4(L) edge-free four-sets on X containing no triple of T (rule 4 ineligible
    on X).
Then an independent checker (written apart from the greedy) recounts all three conditions from T alone.
T is written to mobterm_lk4_triples_L<L>.txt (one sorted triple per line).
"""
import hashlib
import resource
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations

import mobterm
import mobterm_lk
import mobterm_lk3

K = 11
LEVELS = tuple(int(a) for a in sys.argv[1:]) or (11,)   # e.g. `python3 -B mobterm_lk4.py 11 10`
GREEDY_LEVELS = (11,)      # at L=10 the greedy did not end within 18 min (MOBTERM_LK4 §2)


def induced_edges(sites, delta, D):
    X = set(sites)
    E = set()
    for a in sites:
        for b in (-a, delta - a, a + 1, a - 1, a + D, a - D):
            if b in X and b != a:
                E.add(frozenset((a, b)))
    return E


def quads_through(X, a, b):
    """All additive four-sets on X containing the pair {a, b}."""
    out = set()
    for c in X:
        for d in (a + b - c, c + (b - a), c - (b - a)):
            if d in X and len({a, b, c, d}) == 4:
                out.add(frozenset((a, b, c, d)))
    return out


def has_edge(q, E):
    return any(frozenset(p) in E for p in combinations(q, 2))


def greedy(pool, deficit, T2, T3):
    """Kill quads (frozensets) by triples until every heavy pair's deficit is <= 0."""
    by_pair = defaultdict(set)              # heavy pair -> alive pool quads through it
    for q in pool:
        for p in combinations(sorted(q), 2):
            if p in deficit:
                by_pair[p].add(q)
    vt, pt = Counter(), Counter()
    T = set()
    alive = set(pool)
    order = sorted(deficit, key=lambda p: -deficit[p])
    for P in order:
        while deficit[P] > 0:
            best = None
            for q in by_pair[P]:
                gain = sum(1 for p in combinations(sorted(q), 2) if deficit.get(p, 0) > 0)
                for t in combinations(sorted(q), 3):
                    if any(vt[v] >= T3 - 1 for v in t) or any(pt[e] >= T2 - 1 for e in combinations(t, 2)):
                        continue
                    key = (gain, -max(vt[v] for v in t), -max(pt[e] for e in combinations(t, 2)), q, t)
                    if best is None or key[:3] > best[0][:3]:
                        best = (key, q, t)
                    break
            assert best is not None, f"no admissible triple for pair {P}"
            _, q, t = best
            T.add(t)
            for v in t:
                vt[v] += 1
            for e in combinations(t, 2):
                pt[e] += 1
            x, y, z = t
            for w in (x + y - z, x + z - y, y + z - x):     # the three four-sets containing t
                q2 = frozenset((x, y, z, w))
                if len(q2) == 4 and q2 in alive:
                    alive.discard(q2)
                    for p in combinations(sorted(q2), 2):
                        if p in deficit:
                            deficit[p] -= 1
                            by_pair[p].discard(q2)
            assert q not in alive
    return T


def check(sites, E, T, T2, T3, T4, cand):
    """Independent recount from T alone."""
    X = set(sites)
    Tset = {tuple(sorted(t)) for t in T}
    assert len(Tset) == len(T)
    vt, pt = Counter(), Counter()
    for t in Tset:
        assert len(set(t)) == 3 and set(t) <= X
        assert not has_edge(t, E), "stored triple contains an edge"
        for v in t:
            vt[v] += 1
        for e in combinations(t, 2):
            pt[e] += 1
    assert max(vt.values()) < T3 and max(pt.values()) < T2
    worst = 0
    for a, b in cand:
        live = 0
        for q in quads_through(sites, a, b):
            if has_edge(q, E):
                continue
            if any(t in Tset for t in combinations(sorted(q), 3)):
                continue
            live += 1
        worst = max(worst, live)
    assert worst < T4
    return max(vt.values()), max(pt.values()), worst


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    start = time.time()
    *_, sites, sums_used, lengths, _ = mobterm.ep2.embed_mobius(K, K, 9, 5, 5, 30, 5)
    D = lengths[1]
    assert len(sites) == 2473 and sums_used == [0, 5] and D == 191
    X = set(sites)
    E = induced_edges(sites, 5, D)
    assert E == {frozenset((a, b)) for a in X for b in X if a < b and mobterm.relation(a, b, 5, D)}
    assert len(E) == 2583
    sums, diffs = mobterm_lk.site_counts(sites)
    print(f"k={K} n={len(sites)} D={D} |E(G[X])|={len(E)}", flush=True)
    for L in LEVELS:
        T1, T2, T3, T4, T5 = mobterm.thresholds(L, "final")
        # Pairs outside cand lie in < T4 four-sets on X in total, so they are never eligible on X.
        cand = mobterm_lk3.heavy_pairs(sites, sums, diffs, T4)
        pool, deficit = set(), {}
        for a, b in cand:
            free = {q for q in quads_through(sites, a, b) if not has_edge(q, E)}
            assert len(free) == mobterm_lk3.edge_free_pair_load(sites, E, a, b)
            if len(free) >= T4:
                deficit[(a, b)] = len(free) - (T4 - 1)
                pool |= free
        need = sum(deficit.values())
        top = max(deficit.values(), default=0)
        print(f"L={L}: T2={T2} T3={T3} T4={T4}; {len(cand)} pairs in >= T4 four-sets on X, "
              f"{len(deficit)} of them in >= T4 edge-free four-sets (largest excess {top}, total excess "
              f"{need}); pool {len(pool)} four-sets", flush=True)
        if L not in GREEDY_LEVELS:
            print("  greedy not run at this level", flush=True)
            continue
        try:
            T = greedy(pool, dict(deficit), T2, T3)
        except AssertionError as exc:
            print(f"  greedy failed: {exc}", flush=True)
            continue
        mv, mp, worst = check(sites, E, T, T2, T3, T4, cand)
        lines = "".join(f"{a} {b} {c}\n" for a, b, c in sorted(tuple(sorted(t)) for t in T))
        name = f"mobterm_lk4_triples_L{L}.txt"
        with open(name, "w") as fh:
            fh.write(lines)
        digest = hashlib.sha256(lines.encode()).hexdigest()
        print(f"  greedy: {len(T)} edge-free triples on X; checker: max per vertex {mv} < T3={T3}, "
              f"max per pair {mp} < T2={T2}, max live edge-free four-sets through a pair {worst} < T4={T4}; "
              f"{name} sha256 {digest}", flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
