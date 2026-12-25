"""P9al (MOBTERM_TAU7.md §4 [open], task t-71da94211a): Lemma M°° reduced by a deletion lemma; (M) settled at k = 9.

Lemma R (MOBTERM_TAU8 §1, paper): delete j mirror pairs of rows Rd and any 2j columns Cd from H = M(k,k).  What is
left is a subdivision of M(k-2j, k-2j) inside H; a site of T inside it maps to its branch vertex or to an endpoint of the
small edge whose subdivision path carries it, sites on no lifted path (Rd x Cd, ...) vanish.  If the image T' has at most k-2j-2 sites, (M) at
k-2j gives an odd-face K4 in M(k-2j) - T', and it lifts to one in H - T.
This script
  (1) builds the subdivision for every (Rd, Cd) with j = 1, 2 at k = 7, 9 (and j = 1..3 at k = 11) and asserts: each lifted
      path is a path of H, interiors are pairwise disjoint and miss the branch vertices and Rd x Cd, a lifted edge carries
      exactly as many closure edges (0 or 1) as the small edge, so cycle parities are kept;
  (2) for k = 7, 9 enumerates the class Q_k of §2 (one site on each mirror pair, m-1 on the middle row, (C)), which is
      every set Lemma F and the j = 1 case of Lemma R leave; lists its Aut(H)-orbits; applies Lemma R with j <= 2;
  (3) settles every orbit Lemma R leaves by the exact partial-frame search of mobterm_tau7 (unchanged), with every witness
      checked by ep2.verify_k4, asserted to avoid T and replayed under all 2k automorphisms;
  (4) checks Lemma R by actually lifting: for every reduced orbit at k = 7 and a seeded sample of reduced orbits at k = 9,
      a witness for M(k') - T' (partial-frame search at k') is lifted to H and verified by ep2.verify_k4, avoiding T;
  (5) counts the k = 11 class Q_11 (no search).
Deterministic; timings on stderr only; refuses to run without assertions.
Run: python3 -B mobterm_tau8.py > mobterm_tau8.log
"""
import random
import sys
import time
from itertools import combinations, product
from math import comb
from multiprocessing import Pool

if not __debug__:
    raise RuntimeError("run with assertions enabled")

import ep2                                         # noqa: E402
import mobterm_tau7 as M7                          # noqa: E402

_BUILD = {}


def build(k, Rd, Cd):
    """Lemma R's subdivision of M(k', k'), k' = k - |Cd|, in M(k, k) after deleting rows Rd and columns Cd.
    Returns (k', b2s: kept big vertex -> small vertex, interior: big vertex -> small edge, lift: small edge -> big path)."""
    key = (k, tuple(sorted(Rd)), tuple(sorted(Cd)))
    if key in _BUILD:
        return _BUILD[key]
    rows = [r for r in range(k) if r not in Rd]
    cols = [c for c in range(k) if c not in Cd]
    kp = len(rows)
    assert kp == len(cols) and kp % 2 == 1
    B = lambda r, c: r * k + c                     # noqa: E731
    S = lambda i, a: i * kp + a                    # noqa: E731
    b2s = {B(rows[i], cols[a]): S(i, a) for i in range(kp) for a in range(kp)}
    lift = {}
    for i in range(kp):
        assert rows[kp - 1 - i] == k - 1 - rows[i]   # Rd is a union of mirror pairs, so mirror rows stay mirror rows
        for a in range(kp - 1):
            lift[(S(i, a), S(i, a + 1))] = [B(rows[i], c) for c in range(cols[a], cols[a + 1] + 1)]
        # small closure edge (i, k'-1) - (k'-1-i, 0): row i to column k-1, big closure edge, row k-1-i from column 0
        lift[(S(i, kp - 1), S(kp - 1 - i, 0))] = ([B(rows[i], c) for c in range(cols[-1], k)]
                                                  + [B(k - 1 - rows[i], c) for c in range(0, cols[0] + 1)])
    for a in range(kp):
        for i in range(kp - 1):
            lift[(S(i, a), S(i + 1, a))] = [B(r, cols[a]) for r in range(rows[i], rows[i + 1] + 1)]
    interior = {}
    for e, P in lift.items():
        for v in P[1:-1]:
            assert v not in interior and v not in b2s
            interior[v] = e
    _BUILD[key] = (kp, b2s, interior, lift)
    return _BUILD[key]


def check_build(k, Rd, Cd):
    """(1): lifted paths are paths of H, internally disjoint, closure-edge counts kept, Rd x Cd untouched."""
    kp, b2s, interior, lift = build(k, Rd, Cd)
    adjH, _, closure = ep2.mobius(k, k)
    adjS, _, closS = ep2.mobius(kp, kp)
    clo = {frozenset(e) for e in closure}
    cS = {frozenset(e) for e in closS}
    assert {frozenset(e) for e in lift} == {frozenset((u, v)) for u in adjS for v in adjS[u]}
    s2b = {s: b for b, s in b2s.items()}
    for (u, v), P in lift.items():
        assert P[0] == s2b[u] and P[-1] == s2b[v] and len(set(P)) == len(P)
        assert all(y in adjH[x] for x, y in zip(P, P[1:]))
        assert sum(1 for e in zip(P, P[1:]) if frozenset(e) in clo) == (1 if frozenset((u, v)) in cS else 0)
    cross = {r * k + c for r in Rd for c in Cd}
    assert not cross & (set(b2s) | set(interior))
    unused = set(range(k * k)) - set(b2s) - set(interior)   # Rd x Cd, and deleted rows outside the kept row range
    assert all(v // k in Rd for v in unused) and cross <= unused


def image(T, b2s, interior):
    """Smallest T' in M(k'): kept sites map to themselves; every small edge carrying a site needs one endpoint in T'."""
    base = {b2s[v] for v in T if v in b2s}
    edges = sorted({interior[v] for v in T if v in interior})
    edges = [e for e in edges if not (set(e) & base)]
    best = None
    for ch in product((0, 1), repeat=len(edges)):
        Tp = base | {e[x] for e, x in zip(edges, ch)}
        if best is None or len(Tp) < len(best):
            best = Tp
    return tuple(sorted(best))


def reduce_once(k, T, jmax):
    """Lemma R with 1 <= j <= jmax: the first (j, Rd, Cd) (lexicographic) whose image T' has <= k-2j-2 sites."""
    m = (k - 1) // 2
    for j in range(1, jmax + 1):
        for P in combinations(range(m), j):
            Rd = tuple(sorted(set(P) | {k - 1 - r for r in P}))
            for Cd in combinations(range(k), 2 * j):
                kp, b2s, interior, _ = build(k, Rd, Cd)
                Tp = image(T, b2s, interior)
                if len(Tp) <= kp - 2:
                    return j, Rd, Cd, Tp
    return None


def class_Q(k):
    """§2: one site on each mirror pair {r, k-1-r} (r < m), m-1 sites on the middle row, and (C)."""
    m = (k - 1) // 2
    out = []
    for mid in combinations(range(k), m - 1):
        for choice in product(*[[(r, c) for r in (p, k - 1 - p) for c in range(k)] for p in range(m)]):
            T = tuple(sorted([m * k + c for c in mid] + [r * k + c for r, c in choice]))
            if M7.characterised(k, T):
                out.append(T)
    return out


def init(k):
    M7.setup(k)


def lift_witness(k, red, paths_small):
    j, Rd, Cd, Tp = red
    kp, b2s, interior, lift = build(k, Rd, Cd)
    out = {}
    for P in paths_small:
        Q = [None]
        for u, v in zip(P, P[1:]):
            if (u, v) in lift:
                seg = lift[(u, v)]
            else:
                seg = lift[(v, u)][::-1]
            assert Q[-1] in (None, seg[0])
            Q = Q[:-1] + seg
        out[tuple(sorted((Q[0], Q[-1])))] = Q
    return out


def main():
    t0 = time.time()
    nb = 0
    for k, js in ((7, (1, 2)), (9, (1, 2)), (11, (1, 2, 3))):
        m = (k - 1) // 2
        for j in js:
            for P in combinations(range(m), j):
                Rd = sorted(set(P) | {k - 1 - r for r in P})
                for Cd in combinations(range(k), 2 * j):
                    check_build(k, Rd, Cd)
                    nb += 1
    print("Lemma R subdivisions checked (paths of H, internally disjoint, closure counts kept): %d (k=7,9: j<=2; "
          "k=11: j<=3)" % nb)
    _BUILD.clear()
    print("  [builds %.1fs]" % (time.time() - t0), file=sys.stderr)

    for k in (7, 9):
        m = (k - 1) // 2
        M7.setup(k)
        auts = M7.CTX["auts"]
        Q = class_Q(k)
        expect = comb(k, m - 1) * (2 * k) ** m
        orb = {}
        for T in Q:
            orb.setdefault(min(tuple(sorted(g[v] for v in T)) for g in auts), []).append(T)
        assert all(len(o) == 2 * k for o in orb.values())
        reps = sorted(orb)
        print("k=%d: class Q_k: %d sets (of the %d with one site per mirror pair and m-1 on the middle row; the rest "
              "fail (C)), %d Aut-orbits of size 2k" % (k, len(Q), expect, len(reps)))
        gcov = sum(1 for T in reps if M7.covered_middle(k, T))
        print("  orbits settled by Lemma G: %d (G needs the middle row free)" % gcov)
        reds = {T: reduce_once(k, T, 2) for T in reps}
        byj = {}
        for T, r in reds.items():
            key = (r[0], k - 2 * r[0]) if r else None
            byj[key] = byj.get(key, 0) + 1
        left = [T for T in reps if reds[T] is None]
        print("  Lemma R: settled with j=1 (to k'=%d): %d; with j=2 (to k'=%d): %d; left: %d"
              % (k - 2, byj.get((1, k - 2), 0), k - 4, byj.get((2, k - 4), 0), len(left)))
        print("  [k=%d reduced %.1fs]" % (k, time.time() - t0), file=sys.stderr)
        sys.stdout.flush()

        # (3) the orbits Lemma R leaves: exact partial-frame search, witnesses replayed under Aut(H)
        with Pool(3, initializer=init, initargs=(k,)) as pool:
            results = pool.map(M7.solve, left, chunksize=8)
        stat = {}
        nmax = 0
        replayed = 0
        for T, res in results:
            assert res is not None, ("no witness in any partial frame", T)
            key = (M7.TIERS[res[0]], res[3])
            stat[key] = stat.get(key, 0) + 1
            nmax = max(nmax, res[5])
            replayed += M7.replay(T, res[6])
        assert replayed == 2 * k * len(left)
        print("  every orbit Lemma R leaves has an odd-face K4 in a partial frame of H - T, replayed on all %d sets"
              % replayed)
        print("  (tier, T-sites on the frame): %s; max search nodes %d" % (sorted(stat.items()), nmax))
        print("  [k=%d frames %.1fs]" % (k, time.time() - t0), file=sys.stderr)
        sys.stdout.flush()

        # (4) Lemma R checked by lifting real witnesses
        red_reps = [T for T in reps if reds[T] is not None]
        if k == 9:
            red_reps = sorted(random.Random(530).sample(red_reps, 300))
        adjH = ep2.mobius(k, k)[0]
        nlift = 0
        for kp in sorted({k - 2 * reds[T][0] for T in red_reps}):
            todo = [T for T in red_reps if k - 2 * reds[T][0] == kp]
            with Pool(3, initializer=init, initargs=(kp,)) as pool:
                small = pool.map(M7.solve, [reds[T][3] for T in todo], chunksize=8)
            for T, (Tp, res) in zip(todo, small):
                assert res is not None and Tp == reds[T][3]
                big = lift_witness(k, reds[T], res[6])
                chk = ep2.verify_k4(adjH, big)
                assert chk is not None and not (chk[0] & set(T))
                nlift += 1
        print("  Lemma R lifted and verified by ep2.verify_k4 in H, avoiding T: %d reduced orbits (%s)"
              % (nlift, "all" if k == 7 else "seeded sample of 300"))
        print("  [k=%d lifts %.1fs]" % (k, time.time() - t0), file=sys.stderr)
        sys.stdout.flush()

    k, m = 11, 5
    print("k=11: class Q_11 has at most C(11,4)*22^5 = %d sets (before (C)); not searched here" % (comb(k, m - 1) * (2 * k) ** m))


if __name__ == "__main__":
    main()
