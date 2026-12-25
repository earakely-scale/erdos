"""MOBTERM_LK30 (Erdős #530, BOUND P9bp, t-f59a6de6c9): tau_nhp(F) <= 67 for the L = 10 final graph F of
MOBTERM_LK20/LK24 (X = ep2.embed_mobius(11,11,9,5,5,30,5)), answering MOBTERM_LK24 section 3 [open].

  1. F is rebuilt by mobterm_lk16.replay_full (unchanged) and checked against its counts 2403/3077.
  2. [exact computation] A fifth piece class "h-perfect by exact check" (<= 16 vertices): the vertices of
     HSTAB(P) = {x >= 0, x(K) <= 1 for every maximal clique K, x(C) <= (|C|-1)/2 for every odd vertex set C
     carrying a Hamiltonian cycle of P[C]} are enumerated exactly by the double-description method in integer
     arithmetic (homogenised cone; combinatorial adjacency test).  If all are 0/1, HSTAB(P) is the convex hull
     of stable sets, i.e. HSTAB(P) = STAB(P); the count of vertices is asserted to equal the number of stable
     sets.  Controls: C5, K4 pass; the odd wheel W5 fails with its known vertex (2/5,...,2/5; 1/5).
  3. T = LK24's T minus five sites; every block of F - T is split along clique cutsets (mobterm_lk24.split,
     unchanged) into pieces certified by mobterm_lk24.certify (clique / bipartite / series-parallel / almost
     bipartite) or by the exact class.  [paper proof] as in MOBTERM_LK24 section 1 => tau_nhp(F) <= |T| = 67.
  4. [exact computation] For the six other "small piece" sites of LK24 section 3, putting v back into F - T
     creates an induced piece with an exact fractional HSTAB vertex (checked in Fractions: feasible, tight rows
     of full rank n), so F - (T - v) is not h-perfect (h-perfection is hereditary) and v cannot be dropped.
No LP/MILP solver is used.  Imports (mobterm_lk24, lk16, lk8, lk9, lk20 and their helpers) are unchanged.
Run: python3 -IB mobterm_lk30.py > mobterm_lk30.log (timing on stderr).
"""
import resource
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk24 as lk24     # noqa: E402
import mobterm_lk16 as lk16     # noqa: E402
import mobterm_lk8 as lk8       # noqa: E402
import mobterm_lk9 as lk9       # noqa: E402

assert __debug__, "run without -O"

PUT_BACK = [20136, 14788, 20709, 20918, 21482]                 # LK24 section 3 sites with an h-perfect piece
NOT_HP = [12505, 12687, 13078, 13642, 14024, 14606]            # LK24 section 3 sites with a non-h-perfect piece
T = sorted(set(lk24.T) - set(PUT_BACK))
EXACT_MAX = 16



def _norm(r):
    g = 0
    for c in r:
        g = gcd(g, c)
    return tuple(c // g for c in r) if g > 1 else tuple(r)


def hstab_rows(n, A):
    """Rows (b; a) meaning b*t - a.x >= 0: maximal cliques and all odd-cycle vertex sets."""
    rows = []
    # maximal cliques (Bron-Kerbosch on bitmasks)
    def bk(R, P, X):
        if P == 0 and X == 0:
            rows.append((1, R)); return
        while P:
            i = (P & -P).bit_length() - 1
            bk(R | 1 << i, P & A[i], X & A[i])
            P &= ~(1 << i); X |= 1 << i
    bk(0, (1 << n) - 1, 0)
    # odd sets S (|S| >= 5 odd; triangles are cliques) carrying a Hamiltonian cycle of G[S]
    for S in range(1, 1 << n):
        k = bin(S).count("1")
        if k < 5 or k % 2 == 0:
            continue
        s = (S & -S).bit_length() - 1
        # reach[mask] = set of end vertices of paths from s covering mask
        reach = {1 << s: 1 << s}
        for size in range(1, k):
            nxt = {}
            for m, ends in reach.items():
                e = ends
                while e:
                    j = (e & -e).bit_length() - 1; e &= e - 1
                    ext = A[j] & S & ~m
                    while ext:
                        u = (ext & -ext).bit_length() - 1; ext &= ext - 1
                        nxt[m | 1 << u] = nxt.get(m | 1 << u, 0) | 1 << u
            reach = nxt
        if any(ends & A[s] for ends in reach.values()):
            rows.append(((k - 1) // 2, S))
    out = []
    for b, S in rows:
        out.append((b,) + tuple(-1 if S >> i & 1 else 0 for i in range(n)))
    return out


def vertices(n, rows):
    """Extreme rays of {(t,x): x >= 0, t >= 0, r.(t,x) >= 0 for r in rows}; returns integer rays."""
    d = n + 1
    base = [tuple(1 if j == i else 0 for j in range(d)) for i in range(d)]    # t>=0, x_i>=0
    H = list(base)
    rays = [tuple(1 if j == i else 0 for j in range(d)) for i in range(d)]
    for r in rows:
        if r in H:
            continue
        ip = lambda y: sum(a * b for a, b in zip(r, y))
        vals = [ip(y) for y in rays]
        pos = [y for y, v in zip(rays, vals) if v > 0]
        zer = [y for y, v in zip(rays, vals) if v == 0]
        neg = [y for y, v in zip(rays, vals) if v < 0]
        if not neg:
            H.append(r); continue
        Z = {}
        allr = rays
        for y in allr:
            Z[y] = frozenset(i for i, h in enumerate(H) if sum(a * b for a, b in zip(h, y)) == 0)
        new = []
        for p in pos:
            vp = ip(p)
            for q in neg:
                common = Z[p] & Z[q]
                if len(common) < d - 2:
                    continue
                if any(common <= Z[w] for w in allr if w is not p and w is not q):
                    continue
                vq = ip(q)
                new.append(_norm(tuple(vp * b - vq * a for a, b in zip(p, q))))
        rays = pos + zer + new
        H.append(r)
    return rays


def bitgraph(edges):
    V = sorted({v for e in edges for v in e})
    idx = {v: i for i, v in enumerate(V)}
    A = [0] * len(V)
    for a, b in edges:
        A[idx[a]] |= 1 << idx[b]; A[idx[b]] |= 1 << idx[a]
    return V, A


def n_stable(n, A):
    return sum(1 for S in range(1 << n) if all(not (A[i] & S) for i in range(n) if S >> i & 1))


def hperfect_exact(edges):
    """(True, #vertices) iff every vertex of HSTAB is 0/1; else (False, a fractional vertex ray (t; x))."""
    V, A = bitgraph(edges)
    n = len(V)
    rays = vertices(n, hstab_rows(n, A))
    for y in rays:
        t, x = y[0], y[1:]
        assert t > 0, "unbounded ray"
        if any(c not in (0, t) for c in x):
            return False, y
    assert len(set(rays)) == len(rays) == n_stable(n, A)      # the 0/1 vertices are exactly the stable sets
    return True, len(rays)


def rank(M):
    M = [[Fraction(c) for c in r] for r in M]
    rk, cols = 0, len(M[0]) if M else 0
    for c in range(cols):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk


def check_fractional_vertex(edges, y):
    """Exact: x = y[1:]/y[0] lies in HSTAB, is not 0/1, and its tight rows have rank n (a vertex)."""
    V, A = bitgraph(edges)
    n = len(V)
    x = [Fraction(c, y[0]) for c in y[1:]]
    rows = hstab_rows(n, A)
    assert all(c >= 0 for c in x) and any(c not in (0, 1) for c in x)
    tight = [[1 if j == i else 0 for j in range(n)] for i in range(n) if x[i] == 0]
    for r in rows:
        s = r[0] + sum(a * c for a, c in zip(r[1:], x))
        assert s >= 0
        if s == 0:
            tight.append([-a for a in r[1:]])
    assert rank(tight) == n
    return dict(zip(V, x))


def certify30(P, stats):
    k = lk24.certify(P)
    if k is not None:
        return k
    nv = len({v for e in P for v in e})
    if nv <= EXACT_MAX:
        ok, info = hperfect_exact(P)
        if ok:
            stats.append((nv, len(P), info))
            return "h-perfect (exact HSTAB)"
    return None


def decompose(U, nb, TT, stats):
    """Certify every block of F - TT; return (blocks, cut sizes, classes, uncertified pieces)."""
    kinds, cuts, nblocks, bad = Counter(), Counter(), 0, []
    for B in lk9.blocks(U - TT, nb):
        nblocks += 1
        st = [[tuple(e) for e in B]]
        while st:
            P = st.pop()
            k = certify30(P, stats)
            if k is not None:
                kinds[k] += 1
                continue
            s = lk24.split(P)
            if s is None:
                bad.append(P); continue
            cuts[len(s[0])] += 1
            st.extend(s[1])
    return nblocks, cuts, kinds, bad


def controls():
    C5 = [(i, (i + 1) % 5) for i in range(5)]
    W5 = C5 + [(i, 9) for i in range(5)]
    K4 = [(a, b) for a in range(4) for b in range(a + 1, 4)]
    assert hperfect_exact(C5) == (True, 11)
    assert hperfect_exact(K4) == (True, 5)
    ok, y = hperfect_exact(W5)
    assert not ok and y == (5, 2, 2, 2, 2, 2, 1)
    check_fractional_vertex(W5, y)
    print("controls: C5 (11 vertices) and K4 (5) pass; W5 fails with vertex (2/5 x5; hub 1/5)   [exact computation]")


def main():
    t0 = time.time()
    controls()
    sites, D, E = lk8.core()
    events, U, Efin, info = lk16.replay_full(sites, E)
    U = set(U)
    assert len(U) == 2403 and len(Efin) == 3077
    nb = defaultdict(set)
    for e in Efin:
        a, b = tuple(e)
        nb[a].add(b); nb[b].add(a)
    print(f"F (mobterm_lk16.replay_full, L = 10): |U∩X| = {len(U)}, |E(F)| = {len(Efin)}")
    print(f"   [{time.time() - t0:.0f} s] rebuilt F", file=sys.stderr, flush=True)

    TT = set(T)
    assert len(TT) == 67 and TT < set(lk24.T) and TT <= U
    stats = []
    nblocks, cuts, kinds, bad = decompose(U, nb, TT, stats)
    assert not bad, "uncertified piece"
    print(f"3. |T| = {len(TT)} = |T_LK24| - {len(PUT_BACK)}; put back {PUT_BACK}")
    print(f"   F - T has {nblocks} blocks; clique cutsets used: {sorted(cuts.items())} (size: count)")
    print(f"   certified pieces: {sorted(kinds.items())}")
    print(f"   exact-class pieces (vertices, edges, HSTAB vertices = stable sets): {sorted(stats)}")
    print(f"   => F - T is h-perfect and tau_nhp(F) <= {len(TT)}   [exact computation + paper proof]")
    print(f"   T = {sorted(TT)}")
    print(f"   [{time.time() - t0:.0f} s] certified F - T", file=sys.stderr, flush=True)

    print("4. the other LK24 section 3 sites, put back one at a time into F - T:")
    for v in NOT_HP:
        _, _, _, bad = decompose(U, nb, TT - {v}, [])
        small = [P for P in bad if len({x for e in P for x in e}) <= EXACT_MAX]
        assert small
        P = min(small, key=len)
        ok, y = hperfect_exact(P)
        assert not ok
        x = check_fractional_vertex(P, y)
        nv = len(x)
        frac = {s: str(c) for s, c in sorted(x.items()) if c != 0}
        print(f"   v = {v}: uncertified pieces of sizes {sorted(len({a for e in Q for a in e}) for Q in bad)}; "
              f"the {nv}-vertex piece has the HSTAB vertex {frac} (others 0) => F - (T - v) not h-perfect")
        print(f"   [{time.time() - t0:.0f} s] v = {v}", file=sys.stderr, flush=True)
    print(f"SUMMARY: 9 <= tau_nhp(F) <= {len(TT)}  (MOBTERM_LK24: <= 72; lower bound 9 from MOBTERM_LK23)")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - t0:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
