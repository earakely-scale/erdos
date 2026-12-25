"""MOBTERM_LK21 (Erdős #530, BOUND P9bf, t-7d51885bb5): odd cycle transversal upper bound and certified-family lower
bound on tau_nhp(H') for the two 138-edge L=11 covers H' = G[X] + S' of MOBTERM_LK10 section 3 / MOBTERM_LK17
(S' = mobterm_lk10_S138.txt or mobterm_lk10_S138P.txt, SHA-256 checked by mobterm_lk17.host; X = ep2.embed_mobius(11,11,9,5,5,30,5)).

  1. [paper proof] (MOBTERM_LK11 section 2) if H' - T is bipartite then nu_nhp(H') <= tau_nhp(H') <= |T|.
     [exact computation] the hard-coded sets T below (found by a time-limited MILP on the graph with degree-2 paths
     contracted, search code not part of this check, optimality not claimed) are checked here by a BFS 2-colouring of
     H' - T, solver-free, and checked inclusion-minimal.
  2. [exact computation] the MOBTERM_LK12 family re-run on H': the clean Lemma F witnesses (mobterm_lk9.lemma_f_witnesses
     with S', so no S' edge inside and H'[U] = G[X][U], certified by ep3.certify) plus S'-atoms from balls of radius
     2, 3, 4 (at most 36 vertices) around every S' vertex and S' edge, each shrunk ascending (mobterm_lk7.shrink) and
     descending (mobterm_lk12.shrink_desc) and re-certified by mobterm_lk7.certify_exact (census.check_point on the
     induced subgraph H'[U], rational x, w = 1).  Any T with H' - T h-perfect meets every certified witness, so
     tau_nhp(H') >= the minimum hitting number of the family: HiGHS gives it, mobterm_lk12.can_hit re-checks it
     without the solver (no (tau-1)-set hits, the tau-set does).
Imported modules are unchanged.  Run: python3 -IB mobterm_lk21.py > mobterm_lk21.log (timing on stderr).
"""
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk7 as lk7    # noqa: E402
import mobterm_lk9 as lk9    # noqa: E402
import mobterm_lk11 as lk11  # noqa: E402
import mobterm_lk12 as lk12  # noqa: E402
import mobterm_lk17 as lk17  # noqa: E402

assert __debug__, "run without -O"
MAXB = 36
OCT = {
    "S138": [10995, 12714, 14433, 16143, 17853, 18044, 18617, 18808, 18999, 19390, 19572, 19754, 19954, 20145, 20718,
             21291, 22437, 23010, 24720, 26448, 28176],
    "S138P": [10977, 12696, 14415, 16134, 17853, 18044, 18617, 18808, 18999, 19390, 19572, 19754, 19954, 20527, 20718,
              21291, 21482, 23019, 24738, 26448, 28176],
}


def part1(name, X, nb, S):
    T = set(OCT[name])
    assert len(T) == len(OCT[name]) and T <= X
    assert lk11.two_colour(set(X), nb) is None
    assert lk11.two_colour(X - T, nb) is not None
    assert all(lk11.two_colour(X - (T - {v}), nb) is None for v in T)
    Sv = {v for p in S for v in p}
    print(f"1. H' - T is bipartite (BFS 2-colouring, solver-free) for |T| = {len(T)}; T is inclusion-minimal; "
          f"T touches {len(T & Sv)} S' vertices")
    print(f"   T = {sorted(T)}")
    for other in OCT:
        if other != name:
            ok = lk11.two_colour(X - set(OCT[other]), nb) is not None
            print(f"   the {other} set ({len(OCT[other])} vertices) is an OCT of this H' too: {ok}")
    print(f"   => nu_nhp(H') <= tau_nhp(H') <= {len(T)}   [paper proof (MOBTERM_LK11 section 2) + exact computation]; "
          f"below 22: {len(T) < 22}")
    return len(T)


def part2(name, paths, X, nb, S, t0):
    Sv = sorted({v for p in S for v in p})
    specs, LF, n_unclean, n_fail = lk9.lemma_f_witnesses(paths, S, nb)
    print(f"2. Lemma F specs {len(specs)}: {n_unclean} contain an S' edge, {n_fail} fail certification, "
          f"{len(LF)} distinct clean certified witnesses")
    print(f"   [{name} LF {time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
    centres = [("v", (v,)) for v in Sv] + [("e", tuple(sorted(p))) for p in S]
    atoms, tried, cert, seen = {}, 0, 0, set()
    for n_done, (kind, c) in enumerate(centres):
        if n_done % 60 == 0:
            print(f"   centre {n_done}/{len(centres)}, atoms {len(atoms)} [{time.time() - t0:.0f} s]",
                  file=sys.stderr, flush=True)
        for r in (2, 3, 4):
            U = frozenset().union(*(lk7.ball(nb, v, r) for v in c))
            if len(U) > MAXB:
                break
            if U in seen:
                continue
            seen.add(U)
            tried += 1
            if lk7.certify_exact(U, nb) is None:
                continue
            cert += 1
            for A in (frozenset(lk7.shrink(U, nb)), frozenset(lk12.shrink_desc(U, nb))):
                if A not in atoms:
                    got = lk7.certify_exact(A, nb)
                    assert got is not None and got[0][0] > got[0][1]
                    assert any(a in A and b in A for a, b in S)
                    atoms[A] = got[0]
    atom_list = sorted(atoms, key=lambda A: (len(A), sorted(A)))
    print(f"   centres {len(centres)} ({len(Sv)} S' vertices + {len(S)} S' edges); distinct balls tried {tried}, "
          f"certified {cert}; distinct certified S'-atoms {len(atom_list)}, sizes {[len(A) for A in atom_list]}")
    for A in atom_list:
        print(f"   atom {len(A)}: {sorted(A)}")
    lfs = {U for _, U in LF}
    fam = [U for _, U in LF] + [A for A in atom_list if A not in lfs]
    U = sorted(set().union(*fam))
    T, r = lk9.ilp(fam, U, False)
    assert all(W & set(T) for W in fam)
    tau = len(T)
    inc = {}
    for v in U:
        inc.setdefault(frozenset(j for j, W in enumerate(fam) if v in W), v)
    cls = list(inc)
    maxi = sorted((c for c in cls if not any(c < d for d in cls)), key=sorted)
    full = frozenset(range(len(fam)))
    assert not lk12.can_hit(full, tau - 1, maxi) and lk12.can_hit(full, tau, maxi)
    print(f"   family {len(fam)} witnesses; minimum hitting set (HiGHS, mip_gap {r.mip_gap}): {tau}, hitting asserted: "
          f"{sorted(T)}")
    print(f"   solver-free check: {len(cls)} incidence classes, {len(maxi)} maximal; no {tau - 1}-set hits the family, "
          f"a {tau}-set does")
    if atom_list:
        Ta, _ = lk9.ilp(atom_list, sorted(set().union(*atom_list)), False)
        print(f"   minimum hitting set of the S'-atoms alone: {len(Ta)}")
    print(f"   => tau_nhp(H') >= {tau}   [exact computation + paper proof]")
    return tau


def main():
    t0 = time.time()
    paths, X, E = lk17.base()
    print(f"G[X]: |X| = {len(X)}, |E(G[X])| = {len(E)}; ball cap {MAXB} vertices")
    res = {}
    for name, fn, sha in lk17.COVERS:
        S, nb = lk17.host(fn, sha, X, E)
        print(f"== {name}: H' = G[X] + S' ({fn}, SHA-256 ok), |S'| = {len(S)}, |E(H')| = {len(E) + len(S)}")
        ub = part1(name, X, nb, S)
        lb = part2(name, paths, X, nb, S, t0)
        assert lb <= ub
        res[name] = (lb, ub)
        print(f"   summary {name}: 2 <= nu_nhp(H') <= {ub}, {lb} <= tau_nhp(H') <= {ub}")
        print(f"   [{name} {time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
    print("SUMMARY: " + "; ".join(f"{n}: 2 <= nu <= {u}, {l} <= tau <= {u}" for n, (l, u) in res.items()))
    print("ALL CHECKS PASSED")
    print(f"time {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
