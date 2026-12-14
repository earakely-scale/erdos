#!/usr/bin/env python3
"""Independent check of the §6 table of NOTES.md (Erdős #944, squareGraph s 2 2), s = 2..8.

Inputs: only the definitions of NOTES §0 and §5.
  §0: N = 4s² + 1 and D = {i + 2s·j : |i|, |j| ≤ s − 1} ⊂ Z_N; x ~ y iff x ≠ y and y − x ∉ D.
  §5: the maps x ↦ u·x + t with u ∈ {±1, ±2s} and t ∈ Z_N (re-checked here to be automorphisms).
It does not import, exec or open check.py or reduction_check.py.  The table rows of NOTES §6 are
copied into EXPECTED below only to compare the output with at the end; nothing is computed from
them.  Python standard library only, exact integer arithmetic (Python ints as bitmasks).

(a) Classes of maximal independent sets of size ≥ s² − s + 2.  An independent set containing 0
    lies inside D (every element is at difference ∈ D from 0).  So the maximal independent sets
    of G that contain 0 are {0} ∪ C for the maximal cliques C of the "near" graph (x ≈ y iff
    x ≠ y and y − x ∈ D) restricted to D ∖ {0}; a vertex extending {0} ∪ C would lie in D.
    They are listed by Bron–Kerbosch with pivoting.  A branch with current clique R and
    candidates P is cut when |R| + cover(P) < s² − s + 2, where cover(P) is the number of
    cliques of G in a greedy clique cover of P: an independent set meets a clique of G at most
    once.  (Option --plain repeats s ≤ 6 with the weaker bound |R| + |P| and asserts the same
    sets.)  Every set found is re-checked to be independent and maximal from the bitmasks.
    Every class of maximal independent sets under the maps of §5 has members containing 0
    (translate), so the classes are the orbits of the sets found.  The canonical form of a set is
    the smallest sorted tuple among u·M − m (4 multipliers, m ∈ u·M).  Also printed, per
    δ = s² − |M|: the least outside degree min_{x ∉ M} d_M(x) over the classes, compared with
    NOTES §6 lines 152-154 (s for the tile, 1 for every δ ≥ 1).
(b) Direct minimum of e(T) over all T ⊂ Z_N with |T| = s² + 1, for s = 2, 3, without Lemma L5.
    G is a circulant, so we may fix 0 = min T.  For budget b = 0, 1, 2, … a depth-first search
    over increasing vertices decides whether some T has e(T) ≤ b.  A partial set T with k
    vertices still to add (all larger than the last one) is cut when
        e(T) + (sum of the k smallest d_T(y) over the remaining candidates y) > b,
    which is a lower bound because edges among the added vertices only add to e.  The first
    budget that succeeds is the minimum; every smaller budget is refuted exhaustively.  The
    witness is re-checked from D directly.  A second method (deletion_min) confirms both minima:
    a T with e(T) ≤ s − 1 keeps an independent subset of size ≥ s² − s + 2 after deleting one end
    of each edge, so it suffices to run over every independent I ∋ 0 of size s² − s + 2 and every
    (s − 1)-set X outside I.  For s = 2 a plain loop over all C(17, 5) = 6188 five-sets (0 not
    fixed) confirms the minimum a third time.

Why (b) gives 2 for s = 2 while the NOTES §6 table says "none (no T exists)": that column is the
minimum over the search space of Lemma L5 only (sets T with e(T) ≤ s − 1 would have to appear
there).  For s = 2, L5's condition 1 forces δ = 0, i.e. M is the tile, and by L4 no outside vertex
x has d_M(x) ≤ s − 1 − δ = 1, so that search space is empty.  The minimum over *all* 5-sets is
2 = s (for example the tile plus one point), which is what the Theorem claims.

Usage: python3 -I indep_check.py [--plain]
"""
import argparse
import itertools
import sys
import time

# NOTES.md §6 table, lines 143-149: s -> (number of classes, {size: classes}).  Compared only.
EXPECTED = {
    2: (1, {4: 1}),
    3: (2, {9: 1, 8: 1}),
    4: (3, {16: 1, 15: 1, 14: 1}),
    5: (6, {25: 1, 24: 2, 23: 2, 22: 1}),
    6: (15, {36: 1, 35: 2, 34: 4, 33: 2, 32: 6}),
    7: (35, {49: 1, 48: 3, 47: 6, 46: 6, 45: 9, 44: 10}),
    8: (75, {64: 1, 63: 3, 62: 9, 61: 10, 60: 16, 59: 14, 58: 22}),
}
# Direct minima of e(T) over all (s²+1)-sets for s = 2, 3: the Theorem's bound s (NOTES §0, line 26).
# Compared only.
EXPECTED_MIN = {2: 2, 3: 3}


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def mask(xs):
    r = 0
    for x in xs:
        r |= 1 << x
    return r


class Graph:
    """G = squareGraph s 2 2 on Z_N, from NOTES §0."""

    def __init__(self, s):
        self.s = s
        N = self.N = 4 * s * s + 1
        self.D = D = {(i + 2 * s * j) % N for i in range(-(s - 1), s) for j in range(-(s - 1), s)}
        assert len(D) == (2 * s - 1) ** 2 and all((-d) % N in D for d in D)
        self.adj = [mask(y for y in range(N) if y != x and (y - x) % N not in D) for x in range(N)]
        self.near = [mask(y for y in range(N) if y != x and (y - x) % N in D) for x in range(N)]
        for x in range(N):
            assert self.adj[x].bit_count() == N - len(D)  # a regular circulant
        self.units = (1, N - 1, 2 * s, N - 2 * s)
        for u in self.units:  # §5: x -> u x + t is an automorphism iff u·D = D
            assert {(u * d) % N for d in D} == D, u

    def edges(self, T):
        """e(T) straight from the definition (differences outside D)."""
        N, D = self.N, self.D
        return sum(1 for x, y in itertools.combinations(T, 2) if (y - x) % N not in D)

    def is_independent(self, m):
        return all(self.adj[x] & m == 0 for x in bits(m))

    def is_maximal_independent(self, m):
        return self.is_independent(m) and all(
            self.adj[y] & m for y in range(self.N) if not m >> y & 1)


# ---------------------------------------------------------------- (a) classification
def clique_cover(adj, P):
    """Number of cliques of G in a greedy clique cover of the vertex set P (a bitmask)."""
    n = 0
    while P:
        low = P & -P
        P ^= low
        C = P & adj[low.bit_length() - 1]
        while C:
            lw = C & -C
            P &= ~lw
            C &= adj[lw.bit_length() - 1]
        n += 1
    return n


def large_mis_with_0(g, plain=False):
    """All maximal independent sets of G that contain 0 and have >= s²-s+2 elements (bitmasks)."""
    s, adj, near = g.s, g.adj, g.near
    target = s * s - s + 2
    out = []
    bound = (lambda P: P.bit_count()) if plain else (lambda P: clique_cover(adj, P))

    def bk(R, r, P, X):
        if r + bound(P) < target:
            return
        if P == 0:
            if X == 0:
                out.append(R)
            return
        piv, best = -1, -1
        for u in bits(P | X):
            c = (P & near[u]).bit_count()
            if c > best:
                piv, best = u, c
        for v in bits(P & ~near[piv]):
            low = 1 << v
            bk(R | low, r + 1, P & near[v], X & near[v])
            P &= ~low
            X |= low

    bk(1, 1, near[0], 0)
    return out


def orbit0(g, M):
    """The members containing 0 of the class of M under x -> u x + t (as frozensets)."""
    N = g.N
    res = set()
    for u in g.units:
        uM = [(u * x) % N for x in M]
        for t in uM:
            res.add(frozenset((x - t) % N for x in uM))
    return res


def classify(g, plain=False):
    found = large_mis_with_0(g, plain)
    sets = set()
    for m in found:
        assert m & 1 and g.is_maximal_independent(m)
        sets.add(frozenset(bits(m)))
    assert len(sets) == len(found)
    classes = []
    seen = set()
    for S in sorted(sets, key=sorted):
        if S in seen:
            continue
        orb = orbit0(g, S)
        assert orb <= sets, "a class member containing 0 was missed"
        seen |= orb
        classes.append(min(tuple(sorted(T)) for T in orb))
    assert seen == sets
    return sets, classes


def min_outside_degree(g, M):
    m = mask(M)
    return min((g.adj[y] & m).bit_count() for y in range(g.N) if not m >> y & 1)


# ---------------------------------------------------------------- (b) direct minimum of e(T)
def exists_T(g, budget):
    """Some T with 0 = min T, |T| = s²+1 and e(T) <= budget?  Returns T (sorted list) or None."""
    N, adj = g.N, g.adj
    size = g.s * g.s + 1

    def dfs(T, Tl, e, lo, k):
        if k == 0:
            return list(Tl)
        if N - lo < k:
            return None
        deg = [(adj[y] & T).bit_count() for y in range(lo, N)]
        if e + sum(sorted(deg)[:k]) > budget:
            return None
        for i, y in enumerate(range(lo, N - k + 1)):
            if e + deg[i] <= budget:
                Tl.append(y)
                r = dfs(T | 1 << y, Tl, e + deg[i], y + 1, k - 1)
                Tl.pop()
                if r is not None:
                    return r
        return None

    return dfs(1, [0], 0, 1, size - 1)


def direct_min(g):
    for b in itertools.count():
        T = exists_T(g, b)
        if T is not None:
            return b, T


def deletion_min(g):
    """Second method for (b).  If |T| = s²+1 and e(T) <= s-1, deleting one end of each edge leaves
    an independent subset of size >= s²-s+2, so T = I ∪ X with I independent, |I| = s²-s+2,
    |X| = s-1, and e(T) = Σ_{x∈X} d_I(x) + e(X).  By translation 0 ∈ I.  Returns the minimum of
    that expression over all such (I, X) and one minimiser; if it is s, no T has e(T) <= s-1."""
    s, N, adj, near = g.s, g.N, g.adj, g.near
    need = s * s - s + 2
    best = [None, None, 0]

    def indep(I, cand, k):  # independent sets containing 0 are cliques of the near graph
        if k == 0:
            best[2] += 1
            m = mask(I)
            d = [(adj[y] & m).bit_count() for y in range(N)]
            for X in itertools.combinations([y for y in range(N) if not m >> y & 1], s - 1):
                v = sum(d[x] for x in X) + g.edges(X)
                if best[0] is None or v < best[0]:
                    best[0], best[1] = v, sorted(I + list(X))
            return
        for v in bits(cand):
            I.append(v)
            indep(I, cand & near[v] & ~((1 << (v + 1)) - 1), k - 1)
            I.pop()

    indep([0], near[0], need - 1)
    return best


# ---------------------------------------------------------------- main
def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled (not python3 -O)")
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--plain", action="store_true",
                    help="also rerun s <= 6 with the plain bound |R| + |P| and compare")
    args = ap.parse_args()
    t0 = time.time()
    print("(a) maximal independent sets of size >= s^2-s+2, classes under x -> u x + t, u in {+-1, +-2s}")
    for s in range(2, 9):
        t1 = time.time()
        g = Graph(s)
        sets, classes = classify(g)
        by = {}
        for c in classes:
            by[len(c)] = by.get(len(c), 0) + 1
        by = dict(sorted(by.items(), reverse=True))
        print("s=%d N=%d: %d sets contain 0; %d classes %s  (%.1f s)" % (
            s, g.N, len(sets), len(classes), by, time.time() - t1))
        # the unique class of size s² is the tile {i + 2s j : 0 <= i, j < s}
        tile = [i + 2 * s * j for i in range(s) for j in range(s)]
        assert g.is_maximal_independent(mask(tile))
        top = [c for c in classes if len(c) == s * s]
        assert len(top) == 1 and top[0] == min(tuple(sorted(T)) for T in orbit0(g, tile))
        # minimum outside degree min_{x not in M} d_M(x), by delta = s² - |M| (NOTES §6, line 153)
        mod = {}
        for c in classes:
            d = s * s - len(c)
            mod[d] = min(mod.get(d, g.N), min_outside_degree(g, c))
        print("      unique size-s^2 class = tile: ok; min outside degree by delta %s" % dict(sorted(mod.items())))
        assert mod[0] == s and all(v == 1 for d, v in mod.items() if d > 0)
        assert (len(classes), by) == EXPECTED[s], ("differs from NOTES §6", s)
        if args.plain and s <= 6:
            t2 = time.time()
            sets2, _ = classify(g, plain=True)
            assert sets2 == sets
            print("      --plain: bound |R|+|P| gives the same %d sets (%.1f s)" % (len(sets2), time.time() - t2))
    print("(a) all rows s = 2..8 equal NOTES §6 lines 143-149")

    print("(b) direct minimum of e(T) over all T with |T| = s^2+1 (no Lemma L5)")
    for s in (2, 3):
        t1 = time.time()
        g = Graph(s)
        b, T = direct_min(g)
        assert len(set(T)) == s * s + 1 and g.edges(T) == b
        print("s=%d: no T with e(T) <= %d (exhaustive, 0 = min T); min e(T) = %d, attained by %s  (%.1f s)" % (
            s, b - 1, b, T, time.time() - t1))
        assert b == EXPECTED_MIN[s] == s
        t2 = time.time()
        v, T2, nI = deletion_min(g)
        assert len(set(T2)) == s * s + 1 and g.edges(T2) == v == b
        print("      second method: %d independent %d-sets I containing 0, each with every (s-1)-set X"
              " outside: min = %d, e.g. %s  (%.1f s)" % (nI, s * s - s + 2, v, T2, time.time() - t2))
        if s == 2:
            brute = min(g.edges(T) for T in itertools.combinations(range(g.N), s * s + 1))
            print("      plain loop over all C(%d,%d) sets: min e(T) = %d" % (g.N, s * s + 1, brute))
            assert brute == b
    print("(b) the Theorem's bound s is attained and is the minimum for s = 2, 3")
    print("total %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    sys.exit(main())
