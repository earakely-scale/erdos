"""MOBTERM_LK37 (Erdős #530, BOUND P9ca, t-f636aa16ae): a lower bound for tau_nhp(F), F the L = 10 final graph of
MOBTERM_LK16/LK20, from LK27's 98 local atoms plus non-local atoms (induced odd-K4 subdivisions).

  1. F is rebuilt by mobterm_lk16.replay_full (unchanged) and checked against its counts.
  2. LK20's 42 and LK27's 56 atoms are certified again by mobterm_lk7.certify_exact.
  3. mobterm_lk37.json lists further vertex sets A in U.  For each one F[A] is checked to be a subdivision of K4 with
     four odd faces, and certified not h-perfect by an exact point x (values 1/3, 2/3) of the clique/odd-hole polytope
     and an integer weight w with w.x > alpha_w (EP3's certificate; faces may also be triangles here).
  4. refute (exact, memoised, no solver) shows that no h - 1 sites meet all atoms; a stored h-set meets them all.
     [paper proof, LK20 section 2] a T with F - T h-perfect meets every atom, so tau_nhp(F) >= h.
linprog only proposes x inside certify_exact (as in LK20/LK27); no other solver is called.
Run: python3 -IB mobterm_lk37.py > mobterm_lk37.log (timing on stderr).
"""
import json
import random
import resource
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk16 as lk16     # noqa: E402
import mobterm_lk7 as lk7       # noqa: E402
import mobterm_lk8 as lk8       # noqa: E402
import mobterm_lk20 as lk20     # noqa: E402
import mobterm_lk27 as lk27     # noqa: E402
import ep3                      # noqa: E402
import cover                    # noqa: E402
import census                   # noqa: E402

assert __debug__, "run without -O"
BRUTE = 24                      # atoms up to this size are also checked by census.check_point


def certify_k4(A, nb):
    """F[A] is an induced K4 subdivision, not K4, with four odd faces; return (type, path lengths, w.x, alpha_w)."""
    A = set(A)
    g = {v: nb[v] & A for v in A}
    br, P = ep3.k4_structure(g)       # asserts: 4 branch sites, rest degree 2, six paths
    adj, Q, lab = ep3.relabel(br, P)
    n = len(adj)
    assert n == len(A) > 4
    assert sum(a.bit_count() for a in adj) == sum(len(nb[v] & A) for v in A)
    F = ep3.faces(Q)
    assert all(len(C) % 2 == 1 for C in F) and all(len(C) % 2 == 0 for C in ep3.quads(Q))
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if adj[u] >> v & 1]
    # every triangle of F[A] is a face and n > 4, so there is no K4: the clique rows are edges and triangular faces
    tri = {frozenset((u, v, t)) for u, v in edges for t in range(n) if adj[u] >> t & 1 and adj[v] >> t & 1}
    assert tri == {frozenset(C) for C in F if len(C) == 3}
    for r in range(5):
        for B in combinations(range(4), r):
            Z = ep3.heavy_set(adj, Q, B)
            if any(u in Z and v in Z for u, v in edges):
                continue
            if any(2 * len(Z & set(C)) != len(C) - 3 for C in F):
                continue
            x = [Fraction(2 if v in Z else 1, 3) for v in range(n)]
            assert all(x[u] + x[v] <= 1 for u, v in edges)
            assert all(2 * sum(x[v] for v in C) == len(C) - 1 for C in F)
            w = [0] * n
            for u, v in edges:
                if x[u] + x[v] == 1:
                    w[u] += 1
                    w[v] += 1
            for C in F:
                for v in C:
                    w[v] += 1
            val = sum(a * b for a, b in zip(w, x))
            al = cover.alpha_dp(adj, [Q[key] for key in sorted(Q)], w)
            if val > al:
                if n <= BRUTE:            # independent: all cliques, all odd holes, brute-force alpha_w
                    assert census.check_point(sorted(A), g, {v: x[lab[v]] for v in A}, {v: w[lab[v]] for v in A}) \
                        == (val, al)
                return ep3.parity_type(Q), tuple(len(Q[key]) - 1 for key in sorted(Q)), val, al
    raise AssertionError("no certificate")


def refute(fam, k):
    """Exact: (True iff some <= k sites meet every atom of fam, branch nodes, classes).  Bit masks, no solver.

    The class of a site is the set of atoms containing it.  For a set `al` of unmet atoms:
      - classes are restricted to al; only inclusion-maximal ones are kept (a site may be replaced by one whose class
        contains its own);
      - if no class joins two parts of al, the minimum hitting numbers of the parts add;
      - k classes meet at most k * (largest class size) atoms;
      - atoms that pairwise share no site need one site each, so more than k of them exclude k;
      - every hitting set has a site in any fixed atom, so branching on the maximal classes through it is complete;
      - known[al] = (l, u) stores proved bounds l <= minimum hitting number of al <= u."""
    inc = defaultdict(int)
    for i, A in enumerate(fam):
        for v in A:
            inc[v] |= 1 << i
    known, nodes = {}, [0]
    none = (1, len(fam))

    def maximal(C):
        top = []
        for c in sorted(C, key=lambda c: (-c.bit_count(), c)):
            if not any(c & ~m == 0 for m in top):
                top.append(c)
        return top

    def parts(al, top):
        out = []
        while al:
            x, y = 0, al & -al
            while x != y:
                x = y
                for c in top:
                    if c & y:
                        y |= c
            out.append(x)
            al &= ~x
        return sorted(out, key=lambda x: (x.bit_count(), x))

    def go(al, k, C):
        if not al:
            return True
        if k <= 0:
            return False
        lo, up = known.get(al, none)
        if up <= k or lo > k:
            return up <= k
        top = maximal({c & al for c in C if c & al})
        ps = parts(al, top)
        if len(ps) > 1:
            rem = k                                # sites left for parts j, j+1, ...; each part needs at least one
            for j, x in enumerate(ps):
                later = len(ps) - j - 1
                m = next((m for m in range(1, rem - later + 1) if go(x, m, [c for c in top if c & x])), None)
                if m is None:
                    known[al] = (k + 1, up)
                    return False
                rem -= m
            known[al] = (lo, k)
            return True
        nodes[0] += 1
        res = False
        if top[0].bit_count() * k >= al.bit_count():
            deg, nbh = Counter(), defaultdict(int)     # per atom: maximal classes through it, and their union
            for c in top:
                m = c
                while m:
                    b = m & -m
                    m ^= b
                    deg[b] += 1
                    nbh[b] |= c
            free, disjoint = al, 0
            for b in sorted(deg, key=lambda b: (nbh[b].bit_count(), deg[b], b)):
                if free & b:
                    disjoint += 1
                    free &= ~nbh[b]
            if disjoint <= k:
                b = min(deg, key=lambda b: (deg[b], nbh[b].bit_count(), b))
                res = any(go(al & ~c, k - 1, top) for c in top if c & b)
        lo, up = known.get(al, none)
        known[al] = (lo, min(up, k)) if res else (max(lo, k + 1), up)
        return res
    return go((1 << len(fam)) - 1, k, set(inc.values())), nodes[0], len(set(inc.values()))


def control_refute():
    """refute against brute force on 400 small pseudo-random families."""
    rng = random.Random(37)
    seen = Counter()
    for _ in range(400):
        n = rng.randint(4, 11)
        fam = [frozenset(rng.sample(range(n), rng.randint(1, min(4, n)))) for _ in range(rng.randint(2, 12))]
        h = next(k for k in range(n + 1) if any(all(A & set(S) for A in fam) for S in combinations(range(n), k)))
        assert refute(fam, h)[0] and not refute(fam, h - 1)[0]
        seen[h] += 1
    return dict(sorted(seen.items()))


def main():
    t0 = time.time()

    def tick(s):
        print(f"   [{time.time() - t0:.0f} s] {s}", file=sys.stderr, flush=True)
    sites, D, E = lk8.core()
    events, U, Efin, info = lk16.replay_full(sites, E)
    U = set(U)
    assert len(U) == 2403 and len(Efin) == 3077
    nb = defaultdict(set)
    for e in Efin:
        a, b = tuple(e)
        nb[a].add(b)
        nb[b].add(a)
    print(f"1. F (mobterm_lk16.replay_full, L = 10): |U∩X| = {len(U)}, |E(F)| = {len(Efin)}")
    tick("rebuilt F")

    near = [frozenset(A) for A in lk20.ATOMS] + [frozenset(A) for A in lk27.NEW_ATOMS]
    assert len(set(near)) == len(near) == 98
    for A in near:
        assert A <= U
        got = lk7.certify_exact(A, nb)
        assert got is not None and got[0][0] > got[0][1]
    W = set().union(*near)
    h1 = lk27.K_REFUTE + 1
    assert not refute(near, h1 - 1)[0] and refute(near, h1)[0]
    print(f"2. near family: {len(near)} atoms (LK20, LK27) certified by mobterm_lk7.certify_exact, {len(W)} vertices")
    print(f"   controls: refute gives hitting number {h1} here, as mobterm_lk23.BB does in LK27, and agrees with brute "
          f"force on 400 random families (counts by hitting number: {control_refute()})")
    tick("near family done")

    data = json.loads((HERE / "mobterm_lk37.json").read_text())
    far = [frozenset(A) for A in data["atoms"]]
    assert len(set(far)) == len(far) and all(len(A) == len(B) for A, B in zip(far, data["atoms"]))
    types, gaps = Counter(), Counter()
    for i, A in enumerate(far):
        assert A <= U and A not in near
        ty, lens, val, al = certify_k4(A, nb)
        types[ty] += 1
        gaps[str(val - al)] += 1
        print(f"   new atom {i}: |A| = {len(A)}, {ty}, path lengths {lens}, w.x = {val} > alpha_w = {al}")
    print(f"3. new family: {len(far)} induced odd-K4 subdivisions, {sum(1 for A in far if not A & W)} of them disjoint from the near "
          f"atoms, sizes {min(map(len, far))}.."
          f"{max(map(len, far))}, types {dict(sorted(types.items()))}, w.x - alpha_w: {dict(sorted(gaps.items()))}")
    fam = near + far
    hs = data["hitting_set"]
    h = len(set(hs))
    assert set(hs) <= U and all(A & set(hs) for A in fam)
    got, nodes, ncl = refute(fam, h - 1)
    assert not got
    print(f"   {sum(1 for A in far if len(A) <= BRUTE)} atoms of <= {BRUTE} vertices re-checked by census.check_point")
    print(f"4. all {len(fam)} atoms: no hitting set of size <= {h - 1} ({ncl} incidence classes, {nodes} nodes); "
          f"{sorted(hs)} meets them all, so the hitting number is exactly {h}")
    tick("refutation done")
    print(f"   => tau_nhp(F) >= {h}   [exact computation + paper proof]")
    print(f"SUMMARY: {h} <= tau_nhp(F) <= 66 (upper bound: MOBTERM_LK32)")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - t0:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
