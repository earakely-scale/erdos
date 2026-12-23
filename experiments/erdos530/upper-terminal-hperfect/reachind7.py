"""REACHIND7 (Erdos #530, BOUND P5k, t-ec7cde28b1): the ordinary stage is idle on the 921 INDUCED5 level-8
final-table hosts that fail REACHIND3's criterion (2) (REACHIND5.md sec. 4 [open]).

REACHIND2's lemma (Q empty, sigma = 0, as REACHIND3 sec. 2 proves for INDUCED_TERM2 hosts) needs (G3) V* < ell^3,
where V* bounds every initial vertex load.  REACHIND3 bounds the (N3) part of the load at z in X by
(n-1)(R-2)/3.  Here we use the exact (N3) count instead:
    N3(z) = #{additive four-sets {z,w,u,v} in X} = sum_{w in X, w != z} (r(z+w) - 1),
r(s) = #{2-subsets of X with sum s} (each additive four-set has exactly one pair partition with equal sums,
and z lies in exactly one of its two pairs).  Then
    V*' = max( max_c D_c , max_{z in X} ( N3(z) + sum_{e ni z} sum_{c in l(e)} (m_c + 1) ) )
bounds every initial vertex load (REACHIND2 sec. 2 table, rows 5-6, with the X-row made exact), and
(G3') V*' < ell^3 = L^6 replaces (G3).
Steps:
 1. INDUCED5 candidates (reachind5.candidates, unchanged).  A host failing clause 2 at L = 8 has R <= 16*64-1,
    so (n-1)*1021 + 18*1025 >= 3*8^6, i.e. n >= 754; reachind5.exact on every candidate with n >= 754
    and REACHIND5's necessary conditions N1+N2 at L = 8 (implied by L(a,b) = 8, REACHIND5 sec. 2 lemma)
    recomputes the FAIL set, asserted equal to the FAIL lines of reachind5.log.
 2. On each FAIL host: N3(z) exactly (numpy over the sum-representation array), cross-checked by
    sum_z N3(z) = 4 sum_s C(r(s),2) and r_s = reachind5.exact's r_s;
    deg_term(z), D_c, P* (G2), Q = {}, and (G3').
 3. Brute-force validation of the N3(z) formula on small INDUCED5 rows (all four-sets enumerated).
Run (from this directory):  python3 -B reachind7.py > reachind7.log
Imports reachind5, induced_term2, induced unchanged; nothing copied.  Deterministic; timings on stderr.
"""
import re
import sys
import time
from collections import Counter
from itertools import combinations
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
from induced import family
import induced_term2 as it2
import reachind5 as r5

LF = 8
NMIN = 754


def n3_vertex(X):
    """N3(z) for every z in X, exactly.  X is shifted to start at 0 (sums and four-sets are translation
    invariant: z+w = u+v iff (z-t)+(w-t) = (u-t)+(v-t)).  rs[k] = #{2-subsets of X with sum k}, by an exact int64
    convolution.  Cross-check: sum_z N3(z) = 4 * sum_k C(rs[k], 2) (every four-set has 4 vertices)."""
    Xa = np.array(sorted(X), dtype=np.int64)
    Xa -= Xa[0]
    W = int(Xa[-1])
    ind = np.zeros(W + 1, dtype=np.int64)
    ind[Xa] = 1
    S = np.convolve(ind, ind)                 # ordered pairs (x, y), x = y included
    S[2 * Xa] -= 1
    assert np.all(S % 2 == 0)
    rs = S // 2
    M = rs[Xa[:, None] + Xa[None, :]] - 1
    np.fill_diagonal(M, 0)
    n3 = M.sum(axis=1)
    assert int(n3.sum()) == 4 * int((rs * (rs - 1) // 2).sum())
    off = min(X)
    return {int(z) + off: int(v) for z, v in zip(Xa, n3)}, int(rs.max())


def brute_n3(X):
    Xs = sorted(X)
    cnt = Counter()
    by = {}
    for u, v in combinations(Xs, 2):
        by.setdefault(u + v, []).append((u, v))
    for ps in by.values():
        for p, q in combinations(ps, 2):
            for z in (*p, *q):
                cnt[z] += 1
    return {z: cnt[z] for z in Xs}


def host_data(a, b, e):
    sites, labels = it2.row("INDUCED5", a, b)
    adj, _ = family(a, b)
    n = len(adj)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if adj[i] >> j & 1]
    assert len(edges) == n + 2
    need = dict(zip(labels, e["need"]))
    lab = {}
    for i, j in edges:
        cs = r5.carried(sites[i], sites[j], labels)
        assert cs and len(cs) <= 2
        lab[(sites[i], sites[j])] = cs
    return sites, labels, need, lab


def main():
    t0 = time.time()
    print("# REACHIND7 (t-ec7cde28b1): exact (G3) on the INDUCED5 level-8 final-table hosts failing criterion (2)")
    logged = set()
    for line in (HERE / "reachind5.log").read_text().splitlines():
        m = re.match(r"\s+FAIL (\S+) F\((\d+),(\d+)\)", line)
        if m:
            assert m.group(1) == "INDUCED5"
            logged.add((int(m.group(2)), int(m.group(3))))
    print(f"reachind5.log: {len(logged)} FAIL lines (all INDUCED5)")

    # step 3 first (cheap): brute-force validation of the N3(z) formula
    nb = 0
    for a, b in [(5, 7), (5, 9), (7, 9), (9, 11), (11, 13), (13, 15), (21, 23)]:
        sites, _ = it2.row("INDUCED5", a, b)
        got, _ = n3_vertex(sites)
        assert got == brute_n3(sites), (a, b)
        nb += 1
    print(f"N3(z) formula = brute-force four-set count through z on {nb} INDUCED5 rows (F(5,7)..F(21,23))")

    cand, _ = r5.candidates("INDUCED5")
    big = [(a, b) for a, b in cand if a + b + 2 >= NMIN and r5.necessary("INDUCED5", a, b, LF)]
    fails = {}
    for a, b in big:
        e = r5.exact("INDUCED5", a, b)
        if e["L"] == LF and not all(r5.crit2(e["n"], e["R"], e["Delta"], LF)[:2]):
            fails[(a, b)] = e
    assert set(fails) == logged, "FAIL set recomputed identically to reachind5.log"
    print(f"step 1: {len(cand)} INDUCED5 candidates, {len(big)} with n >= {NMIN} and N1+N2 at L={LF}; FAIL set at L={LF} recomputed: "
          f"{len(fails)} pairs, identical to reachind5.log", flush=True)
    print(f"        ({time.time() - t0:.0f} s)", file=sys.stderr, flush=True)

    L = LF
    ell = L * L
    T4o, T5o = ell ** 2, ell ** 3
    worst = None
    stats = []
    for (a, b), e in sorted(fails.items()):
        sites, labels, need, lab = host_data(a, b, e)
        n, R, Delta = e["n"], e["R"], e["Delta"]
        n3, rs = n3_vertex(sites)
        assert rs == e["rs"]
        D = {c: xc + need[c] for c, xc in zip(labels, e["x"])}
        assert max(D.values()) < T4o                                    # Q empty
        assert Delta < ell                                              # (G1)
        Pe = max(R - 2 + sum(need[c] + 1 for c in cs) for cs in lab.values())
        Pstar = max(2, max(D.values()), Pe)
        assert Pstar < T4o                                              # (G2)
        deg = Counter()
        for (u, v), cs in lab.items():
            w = sum(need[c] + 1 for c in cs)
            deg[u] += w
            deg[v] += w
        assert max(deg.values()) <= 6 * (16 * L * L + 1)
        vx = {z: n3[z] + deg[z] for z in sites}
        Vp = max(max(D.values()), max(vx.values()))
        old3 = max(3 * max(D.values()), max((n - 1) * (R - 2) + 3 * deg[z] for z in sites))
        assert 3 * Vp <= old3
        assert Vp < T5o, (a, b, Vp)                                     # (G3')
        zmax = max(sites, key=lambda z: (vx[z], z))
        row = (a, b, n, R, max(n3.values()), (n - 1) * (R - 2) / 3, max(deg.values()), Vp, old3 / 3, zmax)
        stats.append(row)
        if worst is None or Vp > worst[7]:
            worst = row
        print(f"  F({a},{b}) n={n} R={R} (r_s={rs}, r_d={e['rd']}) D_c={list(D.values())} P*={Pstar} < {T4o}; "
              f"max N3(z)={row[4]} vs (n-1)(R-2)/3={row[5]:.1f}; max deg_term={row[6]}; V*'={Vp} < {T5o} "
              f"(REACHIND3 V*={row[8]:.1f})")
    print(f"SUMMARY: (G3') V*' < L^6 = {T5o} on all {len(stats)} hosts; Q empty, (G1), (G2) hold; "
          f"largest V*' = {worst[7]} at F({worst[0]},{worst[1]}) (margin {T5o - worst[7]}); "
          f"max N3(z) over all hosts = {max(s[4] for s in stats)}, "
          f"min ratio (n-1)(R-2)/3 / max N3 = {min(s[5] / s[4] for s in stats):.1f}")
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
