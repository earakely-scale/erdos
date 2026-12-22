#!/usr/bin/env python3
"""THREEMAP (Erdős #530, BOUND P8f, t-176a3b09c8): which three-map signatures carry a non-h-perfect atom?

Signatures (SIGFOLD §2.4 notation; T_d: |x-y| = d, R_s: x+y = s):
  TTT = {T_a, T_b, T_c}         0 < a < b < c <= D
  TTR = {T_a, T_b, R_s}         0 < a < b <= D, s in {0,1}       (translating U by t sends s to s+2t)
  TRR = {T_d, R_s1, R_s2}       d <= D, s1 in {0,1}, s2 = s1+g, 0 < g <= 2D
  RRR = {R_s1, R_s2, R_s3}      s1 in {0,1}, s2 = s1+g1, s3 = s2+g2, 0 < g1, g2, g1+g2 <= 2D

Enumeration of connected U, |U| <= N0 (Wernicke ESU from twomap.py, each set once):
  TTT: min U = 0 (translation invariant).
  with reflections: "near" sets, i.e. U meets I = [(min s - 1)//2 - K, (max s + 1)//2 + K] (K = max
  translation, 0 for RRR).  One edge raises the distance to I by at most 2S+K, S = max(K, max s + 1),
  so every connected near set lies in I widened by N0*(2S+K) on both sides (THREEMAP.md §1,
  "Windows"), and ESU runs from every root in that window.  "Far" sets (all of U outside I) split into L < min I and R > max I with no
  translation edge between L and R; reflecting R gives an induced subgraph of a translation-invariant
  graph on Z x {0,1} (family *-far, root (0,0)), enumerated separately.
For each distinct graph (relabelled by sorted order) that is a candidate (non-bipartite, no clique
cutset; twomap.candidate) the script runs twomap.h_facet_report.  A returned facet is checked exactly
(valid, max 1, rank n) and is neither a clique nor an odd-hole row: an exact certificate that G[U] is
not h-perfect, so G_sigma(U) contains an atom.  Such graphs are logged with U and the facet weights,
together with whether every one-vertex deletion passes the h-test ("minimal"; this part relies on
qhull's facet list being complete, see TWOMAP.md §2).
Standard library + scipy (proposals only).  Refuses -O.
"""
import os
import sys
import time
import resource

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import twomap as T  # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled (no -O)")


def sub(adj, keep):
    idx = [i for i in range(len(adj)) if keep >> i & 1]
    return [sum(1 << j for j, v in enumerate(idx) if adj[u] >> v & 1) for u in idx]


def hp(adj, memo):
    key = (len(adj), tuple(adj))
    if key not in memo:
        memo[key] = len(adj) <= 2 or T.h_facet_report(adj) is None
    return memo[key]


def induced_odd_holes(adj):
    """all induced cycles of odd length >= 5, as bitmasks (DFS from each cycle's least vertex)"""
    n = len(adj)
    out = set()

    def dfs(start, path, mask):
        v = path[-1]
        for u in range(start + 1, n):
            if not adj[v] >> u & 1 or mask >> u & 1:
                continue
            # u may touch only v and (to close) start among path vertices
            inner = mask & ~(1 << v) & ~(1 << start)
            if adj[u] & inner:
                continue
            if adj[u] >> start & 1:
                if len(path) + 1 >= 5 and (len(path) + 1) % 2 == 1:
                    out.add(mask | (1 << u))
                continue
            dfs(start, path + [u], mask | (1 << u))
    for s in range(n):
        for v in range(s + 1, n):
            if adj[s] >> v & 1:
                dfs(s, [s, v], (1 << s) | (1 << v))
    return out


def certify(adj, x):
    """exact certificate that G is not h-perfect: x >= 0 satisfies every clique row and every
    induced odd-hole row, and x(V) > alpha(G).  Returns (alpha, x(V))."""
    from fractions import Fraction as Fr
    n = len(adj)
    x = [Fr(t) for t in x]
    assert len(x) == n and min(x) >= 0
    for K in T.cliques(adj):
        assert sum(x[v] for v in range(n) if K >> v & 1) <= 1, ("clique row", K)
    for C in induced_odd_holes(adj):
        k = bin(C).count("1")
        assert sum(x[v] for v in range(n) if C >> v & 1) <= Fr(k - 1, 2), ("odd-hole row", C)
    alpha = max(bin(S).count("1") for S in T.stable_sets(adj))
    assert sum(x) > alpha
    return alpha, sum(x)


def atom_by_ab(adj):
    """every one-vertex deletion is almost bipartite (one more deletion makes it bipartite),
    hence t-perfect (Fonlupt-Uhry) and h-perfect; with a certificate for G itself, G is an atom"""
    n = len(adj)
    full = (1 << n) - 1
    for v in range(n):
        Gv = sub(adj, full & ~(1 << v))
        m = len(Gv)
        if not any(T.bipartite(sub(Gv, ((1 << m) - 1) & ~(1 << u))) for u in range(m)):
            return False
    return True


def fmt(w):
    return "[" + ",".join(str(x) for x in w) + "]"


def run(name, label, adjfn, nbrs, roots, keep, log, seen, memo, out):
    sets = []
    for r in roots:
        T.esu(nbrs, r, N0, sets)
    assert len(set(sets)) == len(sets), (label, "ESU emitted a set twice")
    sets = [U for U in sets if keep(U)]
    c_here = bad_here = ab_here = rep_here = 0
    for U in sets:
        adj = T.graph(U, adjfn)
        key = (len(adj), tuple(adj))
        if key in seen:
            # the same ordered adjacency was met under an earlier parameter tuple:
            # not a new candidate, but record that this tuple realizes that hit too
            if seen[key] is not None:
                out[seen[key]][7].append(label)
                rep_here += 1
            continue
        seen[key] = None
        if not T.candidate(adj):
            continue
        c_here += 1
        n = len(adj)
        if any(T.bipartite(sub(adj, ((1 << n) - 1) & ~(1 << v))) for v in range(n)):
            ab_here += 1
        w = T.h_facet_report(adj)
        if w is None:
            continue
        bad_here += 1
        n = len(adj)
        minimal = all(hp(sub(adj, ((1 << n) - 1) & ~(1 << v)), memo) for v in range(n))
        m = sum(bin(a).count("1") for a in adj) // 2
        seen[key] = len(out)
        out.append((name, label, sorted(U), n, m, minimal, w, []))
    log(f"  {name} {label}: connected sets {len(sets)}, new candidates {c_here} (almost bipartite {ab_here}), non-h-perfect {bad_here}"
        f" (+{rep_here} realizing an earlier hit)")
    return len(sets), c_here, bad_here, ab_here


def main():
    global N0, D
    import argparse
    ap = argparse.ArgumentParser(description="THREEMAP search")
    ap.add_argument("--n0", type=int, default=7)
    ap.add_argument("--d", type=int, default=5)
    ap.add_argument("--types", default="TTT,TTR,TRR,RRR")
    a = ap.parse_args()
    N0, D = a.n0, a.d
    types = a.types.split(",")
    t0 = time.time()

    def log(s):
        print(s, flush=True)
    log(f"THREEMAP: D={D}, N0={N0}, types={','.join(types)}")
    from fractions import Fraction as Fr
    # sanity: the certificate checker on W5 (rim 2/5, hub 1/5)
    w5 = T.graph(range(6), lambda u, v: u == 5 or v == 5 or abs(u - v) in (1, 4))
    log(f"certificate check W5: alpha, x(V) = {certify(w5, [Fr(2, 5)] * 5 + [Fr(1, 5)])}")
    log("paper family F_TTT (THREEMAP §2.1): sigma = {T_g, T_gk, T_g(k+1)}, U = g*[0, k+1], k even; each row also asserts every one-vertex deletion is almost bipartite")
    for g in (1, 2, 3):
        for k in range(4, 21, 2):
            St = (g, g * k, g * (k + 1))
            adj = T.graph([g * i for i in range(k + 2)], lambda u, v, St=St: abs(u - v) in St)
            x = [Fr(1, 3) if i in (0, 1, k, k + 1) else (Fr(2, 3) if i % 2 == 0 else Fr(1, 3))
                 for i in range(k + 2)]
            al, val = certify(adj, x)
            assert al == k // 2 and val == Fr(k, 2) + Fr(1, 3)
            assert atom_by_ab(adj)
            log(f"  g={g} k={k}: alpha={al}, x(V)={val}")
    log("paper family F_TTR (THREEMAP §2.2): sigma = {T_g, T_2g, R_0}, U = g*{-3,-1,0,1,2,3}; each row also asserts every one-vertex deletion is almost bipartite")
    for g in range(1, 11):
        adj = T.graph([g * u for u in (-3, -1, 0, 1, 2, 3)],
                      lambda u, v, g=g: abs(u - v) in (g, 2 * g) or u + v == 0)
        x = [Fr(2, 3)] + [Fr(1, 3)] * 5          # vertex -3 (the rim vertex not seen by hub 1) gets 2/3
        al, val = certify(adj, x)
        assert al == 2 and val == Fr(7, 3) and sum(bin(a).count("1") for a in adj) == 18
        assert atom_by_ab(adj)
        log(f"  g={g}: alpha={al}, x(V)={val}")
    memo = {}
    summary = []
    hits = {}

    def family(name, gen):
        seen, out = {}, []
        tot = cand = bad = ab = 0
        for label, adjfn, nbrs, roots, keep in gen:
            x, y, z, w = run(name, label, adjfn, nbrs, roots, keep, log, seen, memo, out)
            tot += x
            cand += y
            bad += z
            ab += w
        log(f"{name} total: {tot} connected sets, {cand} distinct candidates, {bad} non-h-perfect "
            f"({sum(1 for o in out if o[5])} minimal)")
        for o in out:
            log(f"    {o[0]} {o[1]} U={o[2]} n={o[3]} m={o[4]} minimal={o[5]} facet w={fmt(o[6])}"
                + (f" also realized by {', '.join(sorted(set(o[7])))}" if o[7] else ""))
        hit = sorted({o[1] for o in out} | {l for o in out for l in o[7]})
        log(f"{name} parameter tuples realizing a non-h-perfect graph: {'; '.join(hit) if hit else 'none'}")
        summary.append((name, tot, cand, bad, sum(1 for o in out if o[5])))
        hits[name] = hit
        if name in ("TRR", "TRR-far", "RRR"):
            # published claim (THREEMAP §1): every candidate of these types is almost bipartite
            assert ab == cand and bad == 0, (name, ab, cand, bad)

    def win(lo, hi, K, S):
        W0, W1 = lo - K - N0 * S, hi + K + N0 * S
        return W0, W1

    if "TTT" in types:
        def g():
            for x in range(1, D + 1):
                for y in range(x + 1, D + 1):
                    for z in range(y + 1, D + 1):
                        St = (x, y, z)
                        yield (f"d={St}", lambda u, v, St=St: abs(u - v) in St,
                               lambda v, St=St: [v + e for e in St] + [v - e for e in St], [0],
                               lambda U: True)
        family("TTT", g())

    def refl_family(name, trans, centres_s):
        """near family on Z with translations trans and reflections centres_s"""
        K = max(trans) if trans else 0
        smax = max(abs(s) for s in centres_s)
        S = max([K, smax + 1])
        lo2, hi2 = min(centres_s), max(centres_s)          # 2*centre bounds
        nlo, nhi = (lo2 - 1) // 2 - K, (hi2 + 1) // 2 + K    # near interval
        W0, W1 = nlo - N0 * (2 * S + K), nhi + N0 * (2 * S + K)

        def nb(v):
            r = [v + e for e in trans] + [v - e for e in trans] + [s - v for s in centres_s if s - v != v]
            return [u for u in r if W0 <= u <= W1]

        def adjfn(u, v):
            return abs(u - v) in trans or (u + v) in centres_s

        def keep(U):
            return any(nlo <= x <= nhi for x in U)
        return adjfn, nb, list(range(W0, W1 + 1)), keep

    def far_family(trans, rungs):
        """graph on Z x {0,1} coded as 2x+side: translations within each side, rung offsets r:
        (x,0) ~ (x - r, 1)"""
        def dec(v):
            return v >> 1, v & 1

        def nb(v):
            x, sd = dec(v)
            r = [2 * (x + e) + sd for e in trans] + [2 * (x - e) + sd for e in trans]
            r += [2 * (x - o) + 1 for o in rungs] if sd == 0 else [2 * (x + o) for o in rungs]
            return r

        def adjfn(u, v):
            (x, p), (y, q) = dec(u), dec(v)
            if p == q:
                return abs(x - y) in trans
            if p == 1:
                x, y = y, x
            return (x - y) in rungs
        return adjfn, nb, [0, 1], lambda U: True

    if "TTR" in types:
        def g():
            for x in range(1, D + 1):
                for y in range(x + 1, D + 1):
                    for s in (0, 1):
                        af, nb, roots, keep = refl_family("TTR", (x, y), (s,))
                        yield (f"d=({x},{y}),s={s}", af, nb, roots, keep)
        family("TTR", g())

        def gf():
            for x in range(1, D + 1):
                for y in range(x + 1, D + 1):
                    af, nb, roots, keep = far_family((x, y), (0,))
                    yield (f"far d=({x},{y})", af, nb, roots, keep)
        family("TTR-far", gf())

    if "TRR" in types:
        def g():
            for d in range(1, D + 1):
                for s1 in (0, 1):
                    for gap in range(1, 2 * D + 1):
                        af, nb, roots, keep = refl_family("TRR", (d,), (s1, s1 + gap))
                        yield (f"d={d},s=({s1},{s1 + gap})", af, nb, roots, keep)
        family("TRR", g())

        def gf():
            for d in range(1, D + 1):
                for gap in range(1, 2 * D + 1):
                    af, nb, roots, keep = far_family((d,), (0, gap))
                    yield (f"far d={d},g={gap}", af, nb, roots, keep)
        family("TRR-far", gf())

    if "RRR" in types:
        def g():
            for s1 in (0, 1):
                for g1 in range(1, 2 * D + 1):
                    for g2 in range(1, 2 * D + 1 - g1):
                        af, nb, roots, keep = refl_family("RRR", (), (s1, s1 + g1, s1 + g1 + g2))
                        yield (f"s=({s1},{s1 + g1},{s1 + g1 + g2})", af, nb, roots, keep)
        family("RRR", g())

    log("SUMMARY (type, connected sets, distinct candidates, non-h-perfect, minimal):")
    for row in summary:
        log("  " + " ".join(str(x) for x in row))
    # published census (THREEMAP §1), asserted for the two documented runs
    if (N0, D) == (7, 5) and types == ["TTT", "TTR", "TRR", "RRR"]:
        assert summary == [("TTT", 48109, 193, 28, 9), ("TTR", 1379874, 383, 7, 4),
                           ("TTR-far", 95258, 50, 0, 0), ("TRR", 1466798, 152, 0, 0),
                           ("TRR-far", 86114, 40, 0, 0), ("RRR", 218488, 11, 0, 0)], summary
        assert hits["TTT"] == ["d=(1, 3, 4)", "d=(1, 4, 5)", "d=(2, 3, 5)", "d=(2, 4, 5)"], hits["TTT"]
        assert hits["TTR"] == ["d=(1,2),s=0", "d=(1,2),s=1", "d=(2,4),s=0"], hits["TTR"]
        log("published census asserted")
    elif (N0, D) == (9, 5) and types == ["RRR"]:
        assert summary == [("RRR", 1648337, 46, 0, 0)], summary
        log("published census asserted")
    ru = resource.getrusage(resource.RUSAGE_SELF)
    print(f"# runtime {time.time() - t0:.1f} s, peak RSS {ru.ru_maxrss // 1024} MB", file=sys.stderr)


N0 = 7
D = 5

if __name__ == "__main__":
    main()
