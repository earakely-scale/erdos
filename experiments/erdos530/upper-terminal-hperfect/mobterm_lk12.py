"""MOBTERM_LK12 (Erdős #530, BOUND P9aw, t-ff295a3cff): a larger certified witness family for the lower bound on
tau_nhp(H), H = G[X] + S the L=11 host of MOBTERM_LK6/LK7/LK9 (X = ep2.embed_mobius(11,11,9,5,5,30,5),
S = mobterm_lk6_S_L11.txt).

Any T with H - T h-perfect meets every certified non-h-perfect induced subgraph of H (h-perfection passes to
induced subgraphs), so tau_nhp(H) >= the minimum hitting set of any certified family.
Family = the 124 clean Lemma F witnesses of LK9 (mobterm_lk9.lemma_f_witnesses, unchanged) plus S-atoms from
  * balls of radius 2, 3, 4 around every S vertex and around every S edge (union of the two end balls),
    of at most MAXB vertices (LK9: radius <= 3, <= 40 vertices, S vertices only, first radius only);
  * each certifying ball shrunk twice: mobterm_lk7.shrink (ascending deletion order) and the same loop in
    descending order.
Every atom is re-certified by mobterm_lk7.certify_exact (census.check_point, rational x, w = 1) and asserted to
contain an S edge; certify_exact uses nb[v] & U, i.e. the induced subgraph H[U].
The minimum hitting set is computed by HiGHS and then checked without the solver: vertices are grouped by
incidence class, only inclusion-maximal classes are kept (a dominated vertex can be swapped for a dominating
one), and an exact branch (pick the unhit witness in the fewest classes, try each class) shows that no
(tau - 1)-set hits the family and the tau-set does.
Imports (ep2, ep3, census, mobterm_lk7, mobterm_lk9 and their imports) are unchanged.
Run: python3 -IB mobterm_lk12.py > mobterm_lk12.log (timing on stderr).
"""
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk7 as lk7   # noqa: E402
import mobterm_lk9 as lk9   # noqa: E402

assert __debug__, "run without -O"
MAXB = 36


def shrink_desc(U, nb):
    """mobterm_lk7.shrink with the deletion order reversed (no minimality assertion; the result is certified)."""
    U = set(U)
    changed = True
    while changed:
        changed = False
        for v in sorted(U, reverse=True):
            if lk7.certify_exact(U - {v}, nb) is not None:
                U.discard(v)
                changed = True
    return U


def can_hit(rem, k, maxi):
    if not rem:
        return True
    if k == 0:
        return False
    j = min(sorted(rem), key=lambda j: sum(1 for c in maxi if j in c))
    return any(can_hit(rem - c, k - 1, maxi) for c in maxi if j in c)


def main():
    t0 = time.time()
    adjH, idx, closure, place, paths, X, E, S, nb = lk7.build()
    assert all(b in nb[a] and a in nb[b] for a, b in S)
    Sv = sorted({v for p in S for v in p})
    print(f"H = G[X] + S: |X| = {len(X)}, |S| = {len(S)}, S touches {len(Sv)} vertices; ball cap {MAXB} vertices")
    specs, LF, n_unclean, n_fail = lk9.lemma_f_witnesses(paths, S, nb)
    print(f"A. clean certified Lemma F witnesses (mobterm_lk9): {len(LF)}")
    print(f"   [{time.time() - t0:.0f} s]", file=sys.stderr, flush=True)

    centres = [("v", (v,)) for v in Sv] + [("e", tuple(sorted(p))) for p in S]
    atoms, balls_tried, balls_cert, seen = {}, 0, 0, set()
    for n_done, (kind, c) in enumerate(centres):
        if n_done % 40 == 0:
            print(f"   centre {n_done}/{len(centres)}, atoms {len(atoms)} [{time.time() - t0:.0f} s]",
                  file=sys.stderr, flush=True)
        for r in (2, 3, 4):
            U = frozenset().union(*(lk7.ball(nb, v, r) for v in c))
            if len(U) > MAXB:
                break
            if U in seen:
                continue
            seen.add(U)
            balls_tried += 1
            if lk7.certify_exact(U, nb) is None:
                continue
            balls_cert += 1
            for A in (frozenset(lk7.shrink(U, nb)), frozenset(shrink_desc(U, nb))):
                if A not in atoms:
                    got = lk7.certify_exact(A, nb)
                    assert got is not None and got[0][0] > got[0][1]
                    assert any(a in A and b in A for a, b in S)
                    atoms[A] = got[0]
    atom_list = sorted(atoms, key=lambda A: (len(A), sorted(A)))
    print(f"B. distinct balls tried {balls_tried}, certified {balls_cert}; distinct certified S-atoms "
          f"{len(atom_list)} (census.check_point, w = 1, rational x, each contains an S edge)")
    print(f"   atom sizes {[len(A) for A in atom_list]}")
    for A in atom_list:
        print(f"   atom {len(A)}: {sorted(A)}")
    print(f"   [{time.time() - t0:.0f} s]", file=sys.stderr, flush=True)

    fam = [U for _, U in LF] + [A for A in atom_list if A not in {U for _, U in LF}]
    U = sorted(set().union(*fam))
    T, r = lk9.ilp(fam, U, False)
    assert all(W & set(T) for W in fam)
    tau = len(T)
    print(f"C. family {len(fam)} witnesses; minimum hitting set (HiGHS, mip_gap {r.mip_gap}): {tau}, "
          f"hitting asserted: {sorted(T)}")
    inc = {}
    for v in U:
        inc.setdefault(frozenset(j for j, W in enumerate(fam) if v in W), v)
    cls = list(inc)
    maxi = sorted((c for c in cls if not any(c < d for d in cls)), key=sorted)
    full = frozenset(range(len(fam)))
    no_less = not can_hit(full, tau - 1, maxi)
    yes = can_hit(full, tau, maxi)
    assert no_less and yes
    print(f"   solver-free check: {len(cls)} incidence classes, {len(maxi)} maximal; no {tau - 1}-set hits the family, "
          f"a {tau}-set does")
    Ta, _ = lk9.ilp(atom_list, sorted(set().union(*atom_list)), False)
    print(f"   minimum hitting set of the S-atoms alone: {len(Ta)}")
    print(f"   => tau_nhp(H) >= {tau}   [exact computation]")
    print("ALL CHECKS PASSED")
    print(f"time {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
