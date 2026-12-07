#!/usr/bin/env python3
"""Computer-assisted part of the proof in NOTES.md §6 (standard library only).

Run:  python3 -B reduction_check.py [smax]      (default smax = 8)

For each s it
  (1) enumerates, up to the automorphisms x -> u*x + t (u in {1, -1, 2s, -2s}), every maximal
      independent set M of G_s = squareGraph s 2 2 with |M| >= s^2 - s + 2 (Bron-Kerbosch with
      pivoting on the near graph, pruned by the K4-cell bound of L3);
  (2) for each such M and each c with max(1, delta+1) <= c <= s-1 (delta = s^2 - |M|) searches
      every T = (M \\ R) u X with |X| = c, X outside M, |R| = c-1-delta, in which every x in X has
      at least one neighbour in M \\ R, and records min e(T).
L5 (NOTES §6) shows that a set T with |T| = s^2+1 and e(T) <= s-1 must appear in search (2).
The script asserts that min e(T) >= s, which proves the theorem for that s.
"""
import sys
from itertools import combinations


def setup(s):
    N = 4 * s * s + 1
    D = {(i + 2 * s * j) % N for i in range(-s + 1, s) for j in range(-s + 1, s)}
    far = [d not in D for d in range(N)]
    far[0] = False
    near_nb = []
    for x in range(N):
        m = 0
        for y in range(N):
            if y != x and not far[(y - x) % N]:
                m |= 1 << y
        near_nb.append(m)
    # K4 cells of L3 for v = 0, pulled back from G' = 2G to G (x' -> x' * 2^{-1})
    inv2 = (N + 1) // 2
    cells = []
    for l in range(s):
        for k in range(s):
            pts = [((1 + a + 2 * s * b) * inv2) % N
                   for a in (2 * l, 2 * l + 1) for b in (2 * k, 2 * k + 1)]
            assert all(far[(p - q) % N] for p in pts for q in pts if p != q)
            cells.append(sum(1 << p for p in pts))
    assert sum(bin(c).count("1") for c in cells) == N - 1
    return N, far, near_nb, cells


def canon(s, N, elems):
    """Minimal bitmask of u*M + t over u in {1,-1,2s,-2s} and t with 0 in the image."""
    full = (1 << N) - 1
    best = None
    for u in (1, N - 1, 2 * s, N - 2 * s):
        img = [(u * x) % N for x in elems]
        mask = sum(1 << y for y in img)
        for y in img:  # translate y to 0: rotate right by y
            r = ((mask >> y) | (mask << (N - y))) & full
            if best is None or r < best:
                best = r
    return best


def maximal_classes(s, N, near_nb, cells):
    L = s * s - s + 2
    found = {}
    R = [0]

    def cellbound(P):
        return sum(1 for c in cells if P & c)

    def bk(P, X):
        if len(R) + cellbound(P) < L:
            return
        if not P:
            if not X:
                key = canon(s, N, R)
                found.setdefault(key, len(R))
            return
        # pivot u in P u X maximising |P & N(u)|
        PX = P | X
        best_u, best_c = -1, -1
        while PX:
            low = PX & -PX
            u = low.bit_length() - 1
            PX ^= low
            c = (P & near_nb[u]).bit_count()
            if c > best_c:
                best_c, best_u = c, u
        cand = P & ~near_nb[best_u]
        while cand:
            low = cand & -cand
            v = low.bit_length() - 1
            cand ^= low
            R.append(v)
            bk(P & near_nb[v], X & near_nb[v])
            R.pop()
            P &= ~low
            X |= low
            if len(R) + cellbound(P) < L:
                return

    bk(near_nb[0], 0)
    return [([x for x in range(N) if key >> x & 1], n) for key, n in found.items()]


def min_edges_over_reduction(s, N, far, M):
    """Search (2) for one maximal independent set M; returns min e(T) (or None if no T)."""
    Mset = set(M)
    delta = s * s - len(M)
    assert delta >= 0
    nbrM = {x: [y for y in M if far[(x - y) % N]] for x in range(N) if x not in Mset}
    assert all(nbrM[x] for x in nbrM)  # M is maximal
    pool = [x for x in nbrM if len(nbrM[x]) <= s - 1 - delta]
    best = None
    for c in range(max(1, delta + 1), s):
        rem = c - 1 - delta
        for X in combinations(pool, c):
            eX = sum(1 for x, y in combinations(X, 2) if far[(x - y) % N])
            U = sorted(set().union(*(nbrM[x] for x in X)))
            for r in range(0, min(rem, len(U)) + 1):
                if len(M) - len(U) < rem - r:
                    continue
                for Rm in combinations(U, r):
                    Rs = set(Rm)
                    degs = [sum(1 for y in nbrM[x] if y not in Rs) for x in X]
                    if min(degs) < 1:
                        continue
                    e = eX + sum(degs)
                    if best is None or e < best:
                        best = e
    return best


def main():
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for s in range(2, smax + 1):
        N, far, near_nb, cells = setup(s)
        classes = maximal_classes(s, N, near_nb, cells)
        overall = None
        sizes = {}
        mindeg = {}  # delta -> min over classes of min_{x not in M} d_M(x)
        tile = {(i + 2 * s * j) % N for i in range(s) for j in range(s)}
        for M, n in classes:
            assert len(M) == n and 0 in M
            sizes[n] = sizes.get(n, 0) + 1
            delta = s * s - n
            Ms = set(M)
            if delta == 0:  # the only maximal independent sets of size s^2 are tile translates
                assert any({(t + c) % N for t in tile} == Ms for c in range(N)), (s, M)
            md = min(sum(1 for y in M if far[(x - y) % N]) for x in range(N) if x not in Ms)
            mindeg[delta] = min(md, mindeg.get(delta, md))
            m = min_edges_over_reduction(s, N, far, M)
            if m is not None:
                assert m >= s, ("counterexample candidate", s, M, m)
                overall = m if overall is None else min(overall, m)
        print(f"s={s}: {len(classes)} classes of maximal independent sets of size >= {s*s-s+2} "
              f"(by size: {dict(sorted(sizes.items(), reverse=True))}); "
              f"min outside degree by delta: {dict(sorted(mindeg.items()))}; "
              f"min e(T) over the reduction = {overall}; theorem holds for s={s}", flush=True)


if __name__ == "__main__":
    main()
