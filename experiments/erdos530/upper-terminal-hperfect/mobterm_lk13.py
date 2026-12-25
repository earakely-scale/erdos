"""MOBTERM_LK13 (Erdős #530, BOUND P9ax, t-d0bd9c33f9): the fractional h-perfect deletion number tau*_nhp(H) of the
L=11 host H = G[X] + S (X = ep2.embed_mobius(11,11,9,5,5,30,5), S = mobterm_lk6_S_L11.txt; MOBTERM_LK7 §3 [open]).

tau*_nhp(H) = min sum_v z_v over z >= 0 with z(W) >= 1 for every W such that H[W] is not h-perfect
            = max sum_W y_W over y >= 0 with sum_{W ∋ v} y_W <= 1 for every v (LP duality).

  1. [exact computation + paper proof] Lower bound.  The certified family of MOBTERM_LK9 §2 is rebuilt with the
     imported functions: the 124 Lemma F witnesses with no S chord inside (ep3.k4_structure + ep3.certify on H[U])
     and the S-atoms from balls (census.check_point, rational x).  Every member is induced in H and not h-perfect by
     its certificate.  A fractional packing y over this family is found by LP, made exact with Fractions, and every
     vertex load is asserted <= 1.  Weak duality gives tau*_nhp(H) >= sum y.  An exact dual z (z(W) >= 1 asserted
     for every member) shows sum y is the LP optimum over this family.
  2. [paper proof + exact computation] Upper bound.  z = indicator of mobterm_lk11.T_H (H - T_H bipartite, checked
     again here) is a fractional cover: every non-h-perfect H[W] contains an odd cycle (bipartite => perfect =>
     h-perfect), and every odd cycle meets T_H.  So tau*_nhp(H) <= 22.
  3. [exact computation] Loss count: how many Lemma F specs contain an S edge (not induced as certified).
Imports (ep2, ep3, census, mobterm_lk4, mobterm_tau6, mobterm_lk7, mobterm_lk9, mobterm_lk11) are unchanged.
Run: python3 -IB mobterm_lk13.py > mobterm_lk13.log (timing on stderr).
"""
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk7 as lk7    # noqa: E402
import mobterm_lk9 as lk9    # noqa: E402
import mobterm_lk11 as lk11  # noqa: E402

assert __debug__, "run without -O"

DEN = 10 ** 6


def family(paths, S, nb, t0):
    """MOBTERM_LK9 §2's certified family, rebuilt with the same imported calls (W_F first)."""
    WF, _, _, val, al = lk7.clean_witness(paths, S, nb)
    assert val > al
    atoms = {}
    for n_done, v in enumerate(sorted({v for p in S for v in p})):
        if n_done % 40 == 0:
            print(f"   ball {n_done}, atoms {len(atoms)} [{time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
        for r in (2, 3):
            U = lk7.ball(nb, v, r)
            if len(U) > 40 or lk7.certify_exact(U, nb) is None:
                continue
            A = frozenset(lk7.shrink(U, nb))
            if A not in atoms:
                (wv, a), _ = lk7.certify_exact(A, nb)
                assert wv > a
                atoms[A] = (wv, a)
            break
    specs, LF, n_unclean, n_fail = lk9.lemma_f_witnesses(paths, S, nb)
    assert lk9.fam_ok(LF, WF)
    atom_list = sorted(atoms, key=lambda A: (len(A), sorted(A)))
    for A in atom_list:
        assert any(p[0] in A and p[1] in A for p in S)
    fam = [frozenset(WF)] + [U for _, U in LF if U != frozenset(WF)] + atom_list
    assert len(set(fam)) == len(fam)
    return fam, len(LF), atom_list, specs, n_unclean, n_fail


def exact_lp(fam, U):
    """Exact optimal fractional packing y (loads <= 1) and fractional hitting z (z(W) >= 1) of fam over U."""
    ui = {v: i for i, v in enumerate(U)}
    A = np.zeros((len(U), len(fam)))
    for j, W in enumerate(fam):
        for v in W:
            A[ui[v], j] = 1
    rp = linprog(-np.ones(len(fam)), A_ub=A, b_ub=np.ones(len(U)), bounds=(0, None), method="highs")
    rd = linprog(np.ones(len(U)), A_ub=-A.T, b_ub=-np.ones(len(fam)), bounds=(0, None), method="highs")
    assert rp.status == 0 and rd.status == 0
    y = [max(Fraction(0), Fraction(float(t)).limit_denominator(DEN)) for t in rp.x]
    z = {U[i]: max(Fraction(0), Fraction(float(rd.x[i])).limit_denominator(DEN)) for i in range(len(U))}
    load = {v: Fraction(0) for v in U}
    for j, W in enumerate(fam):
        for v in W:
            load[v] += y[j]
    peak = max(load.values())
    if peak > 1:
        y = [t / peak for t in y]
    cov = min(sum(z[v] for v in W) for W in fam)
    if cov < 1:
        z = {v: t / cov for v, t in z.items()}
    # exact re-checks
    load = {v: Fraction(0) for v in U}
    for j, W in enumerate(fam):
        for v in W:
            load[v] += y[j]
    assert all(t >= 0 for t in y) and max(load.values()) <= 1
    assert all(t >= 0 for t in z.values()) and all(sum(z[v] for v in W) >= 1 for W in fam)
    return y, z, max(load.values()), -rp.fun


def main():
    t0 = time.time()
    adjH, idx, closure, place, paths, X, E, S, nb = lk7.build()
    Sv = {v for p in S for v in p}
    print(f"H = G[X] + S: |X| = {len(X)}, |E(G[X])| = {len(E)}, |S| = {len(S)}, S touches {len(Sv)} vertices")
    print(f"   [{time.time() - t0:.0f} s build]", file=sys.stderr)

    # 1. lower bound
    fam, nLF, atom_list, specs, n_unclean, n_fail = family(paths, S, nb, t0)
    print(f"1. certified family (MOBTERM_LK9 §2, rebuilt): {nLF} clean Lemma F witnesses + {len(atom_list)} S-atoms "
          f"(sizes {[len(A) for A in atom_list]}) = {len(fam)} members, all induced in H and certified non-h-perfect")
    for j, W in enumerate(fam):
        assert W <= set(X)
        if j < nLF:
            assert not any(a in W and b in W for a, b in S)   # H[W] = G[X][W]
    U = sorted(set().union(*fam))
    print(f"   [{time.time() - t0:.0f} s family]", file=sys.stderr)
    results = {}
    for name, sub in (("clean Lemma F witnesses only", fam[:nLF]), ("S-atoms only", fam[nLF:]), ("whole family", fam)):
        Us = sorted(set().union(*sub))
        y, z, peak, lpval = exact_lp(sub, Us)
        beta, upper = sum(y), sum(z.values())
        results[name] = (beta, upper)
        supp = sum(1 for t in y if t)
        print(f"   {name}: {len(sub)} members; exact packing sum y = {beta} = {float(beta):.6f} "
              f"(support {supp}, max vertex load {peak}, asserted <= 1); exact dual sum z = {upper} "
              f"= {float(upper):.6f} (z(W) >= 1 asserted); HiGHS LP value {lpval:.6f}")
        if name == "whole family":
            ys = sorted(set(y) - {0})
            print(f"     packing weights used: {[str(t) for t in ys]}")
            zs = sorted((v, t) for v, t in z.items() if t)
            print(f"     dual support ({len(zs)} vertices): {[(v, str(t)) for v, t in zs]}")
    beta, upper = results["whole family"]
    print(f"   => tau*_nhp(H) >= {beta} = {float(beta):.6f}   [exact computation + weak LP duality]")
    print(f"   (the LP optimum over this family lies in [{float(beta):.6f}, {float(upper):.6f}]; "
          f"{'it is exactly ' + str(beta) if beta == upper else 'not closed'})")

    # 2. upper bound
    TH = set(lk11.T_H)
    assert len(TH) == 22 and TH <= set(X)
    assert lk11.two_colour(set(X) - TH, nb) is not None
    assert all(W & TH for W in fam)
    print(f"2. z = 1 on mobterm_lk11.T_H ({len(TH)} vertices): H - T_H bipartite (BFS, checked); every certified "
          f"member meets T_H (checked)")
    print(f"   => tau*_nhp(H) <= tau_nhp(H) <= {len(TH)}   [paper proof: bipartite => h-perfect]")

    # 3. loss count
    print(f"3. Lemma F specs: {len(specs)}; {n_unclean} contain both ends of an S edge (their G[X] certificate does "
          f"not apply in H), {n_fail} clean but not certified")
    print(f"SUMMARY: {float(beta):.6f} = {beta} <= tau*_nhp(H) <= {len(TH)}")
    print("ALL CHECKS PASSED")
    print(f"time {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
