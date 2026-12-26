"""MOBTERM_LK31 (Erdős #530, BOUND P9br, t-4ee5299bde): tau_nhp(H) >= TAU for the L=11 host H = G[X] + S of
MOBTERM_LK6/LK7/LK25, by certified non-h-perfect induced subgraphs that may run through S edges.

Input: mobterm_lk31_witnesses.txt, one line "weight: vertex set U" per witness (found by a
randomised search that is not part of this check, MOBTERM_LK31.md section 3).  For every U the script takes the full induced subgraph H[U], S edges included, and
  - if H[U] is exactly a K4 subdivision (ep3.k4_structure) with four odd faces of length >= 5: ep3.certify gives
    x >= 0 satisfying every edge and odd-hole inequality of H[U] and w >= 0 with w.x > alpha_w(H[U]);
  - otherwise (a ball atom of MOBTERM_LK12): mobterm_lk7.certify_exact (w = 1, census.check_point, rational x).
Every K4 witness with at most SMALL vertices is also given to mobterm_lk7.certify_exact, as a second certifier.
certify_exact uses an LP only to propose x; census.check_point verifies x exactly.

Hitting number: no (TAU - 1)-set hits the family, by an exact branch and bound without a solver (branch on a witness
with few inclusion-maximal incidence classes; a class whose branch failed is dropped from the later branches; prune
by a greedy packing of witnesses sharing no class, and by the stored weights: they sum to at most UNIT on every
class, which is asserted, so k vertices cover weight at most k * UNIT).
Consistency: MOBTERM_LK29's 21-set T, for which H - T is h-perfect, must meet every witness; asserted.
Imported modules are unchanged.  Run: python3 -IB mobterm_lk31.py > mobterm_lk31.log (timing on stderr).
"""
import hashlib
import sys
import time
from collections import Counter
from operator import getitem
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import ep3                  # noqa: E402
import mobterm_lk7 as lk7   # noqa: E402
import mobterm_lk29 as lk29  # noqa: E402

if not __debug__:
    raise RuntimeError("run without -O")
TAU = 10
SMALL = 30
UNIT = 10 ** 6
WIT = "mobterm_lk31_witnesses.txt"
WIT_SHA = "94dfd82b4fb931d4bf6fc06139812043fae3db9ee717a6c107ce93cd460b132e"


def k4_certified(U, nb):
    """None if H[U] is not exactly a K4 subdivision with four odd faces of length >= 5 (the shape ep3.certify takes);
    else True iff ep3.certify gives w.x > alpha_w."""
    try:
        br, P = ep3.k4_structure({v: nb[v] & U for v in U})
    except AssertionError:
        return None
    adj, Q, _ = ep3.relabel(br, P)
    if any(len(C) % 2 == 0 or len(C) < 5 for C in ep3.faces(Q)):
        return None
    cert = ep3.certify(adj, Q)
    return cert is not None and cert[3] > cert[4]


def maximal_classes(fam):
    """Bitmask of witnesses containing v, for all v; keep the inclusion-maximal masks."""
    inc = {}
    for j, W in enumerate(fam):
        for v in W:
            inc[v] = inc.get(v, 0) | 1 << j
    masks = sorted(set(inc.values()), key=lambda m: (-m.bit_count(), m))
    maxi = []
    for m in masks:
        if not any(m & e == m for e in maxi):
            maxi.append(m)
    return len(masks), maxi


def hittable(n, k, maxi, wt):
    """(True iff some k classes cover all n witnesses, number of search nodes).  Exact, no solver.

    wt: integers >= 0 with sum <= UNIT over every class (asserted), so k classes cover weight at most k * UNIT."""
    assert len(wt) == n and min(wt) >= 0
    assert all(sum(wt[j] for j in range(n) if c >> j & 1) <= UNIT for c in maxi)
    table = [[sum(wt[b + i] for i in range(8) if v >> i & 1 and b + i < n) for v in range(256)] for b in range(0, n, 8)]
    n_bytes = len(table)
    wc = [sum(1 << i for i, c in enumerate(maxi) if c >> j & 1) for j in range(n)]      # classes meeting witness j
    union = [0] * n                                                                     # witnesses sharing a class
    for c in maxi:
        for j in range(n):
            if c >> j & 1:
                union[j] |= c
    order = sorted(range(n), key=lambda j: (union[j].bit_count(), wc[j].bit_count(), j))
    nodes = 0

    def rec(rem, k, allowed):
        """Can k classes of `allowed` cover rem?"""
        nonlocal nodes
        nodes += 1
        if not rem:
            return True
        if sum(map(getitem, table, rem.to_bytes(n_bytes, "little"))) > k * UNIT:
            return False
        # greedy packing: witnesses no two of which share a class need one class each
        free, packed, best, few = rem, 0, None, None
        for j in order:
            if free >> j & 1:
                packed += 1
                if packed > k:
                    return False
                free &= ~union[j]
                m = (wc[j] & allowed).bit_count()
                if few is None or m < few:
                    best, few = j, m
        cs = sorted((i for i in range(len(maxi)) if (wc[best] & allowed) >> i & 1),
                    key=lambda i: (-(maxi[i] & rem).bit_count(), i))
        tried = []
        for i in cs:
            got = maxi[i] & rem
            # a cover using class i, whose part of rem lies in that of a failed class, could use the failed one instead
            if not any(got & t == got for t in tried):
                if rec(rem & ~got, k - 1, allowed):
                    return True
                tried.append(got)
            allowed &= ~(1 << i)            # no cover uses class i (with these allowed classes)
        return False

    return rec((1 << n) - 1, k, (1 << len(maxi)) - 1), nodes


def main():
    t0 = time.time()
    adjH, idx, closure, place, paths, X, E, S, nb = lk7.build()
    print(f"H = G[X] + S: |X| = {len(X)}, |E(G[X])| = {len(E)}, |S| = {len(S)}")
    print(f"   [{time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
    raw = (HERE / WIT).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == WIT_SHA
    rows = [ln.split(":") for ln in raw.decode().splitlines()]
    wt = [int(a) for a, _ in rows]
    fam = [frozenset(map(int, b.split())) for _, b in rows]
    assert len(set(fam)) == len(fam) and all(U <= X for U in fam)
    kinds, twice, chords = Counter(), 0, Counter()
    for U in fam:
        k4 = k4_certified(U, nb)
        assert k4 is not False
        ns = sum(a in U and b in U for a, b in S)
        kind = "odd-K4 subdivision" if k4 else "ball atom"
        kinds[kind] += 1
        chords[kind, ns > 0] += 1
        if k4 is None or len(U) <= SMALL:
            got = lk7.certify_exact(U, nb)
            if k4 is None:
                assert got is not None
            if got is not None:
                assert got[0][0] > got[0][1]
                twice += k4 is not None
    print(f"A. {len(fam)} witnesses ({WIT}, SHA-256 checked), every one certified non-h-perfect on the full H[U]:")
    for kind in sorted(kinds):
        print(f"   {kind}: {kinds[kind]}, of which {chords[kind, True]} contain S edges and {chords[kind, False]} do not")
    print(f"   odd-K4 subdivisions with <= {SMALL} vertices also certified by mobterm_lk7.certify_exact: {twice} of "
          f"{sum(1 for U in fam if len(U) <= SMALL and k4_certified(U, nb))}")
    sz = sorted(map(len, fam))
    print(f"   sizes: min {sz[0]}, median {sz[len(sz) // 2]}, max {sz[-1]}")
    print(f"   [{time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
    n_cls, maxi = maximal_classes(fam)
    print(f"B. {n_cls} incidence classes, {len(maxi)} maximal; stored weights: total {sum(wt)} / {UNIT}, at most {UNIT} "
          f"on every class, so a hitting set needs at least {-(-sum(wt) // UNIT)} vertices without any search")
    ok, nodes = hittable(len(fam), TAU - 1, maxi, wt)
    assert not ok
    print(f"   solver-free branch and bound: no {TAU - 1}-set hits the "
          f"family ({nodes} search nodes)")
    T29 = set(lk29.T)
    assert len(T29) == 21 and all(U & T29 for U in fam)
    print("   consistency: MOBTERM_LK29's 21-set T (H - T h-perfect) meets every witness, as it must")
    print(f"   => tau_nhp(H) >= {TAU}   [exact computation + paper proof]")
    print("ALL CHECKS PASSED")
    print(f"time {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
