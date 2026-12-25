"""MOBTERM_LK17 (Erdős #530, BOUND P9bb, t-9afaeb25c4): nu_nhp for the 138-edge L=11 covers of MOBTERM_LK10 section 3.

For each of S' = mobterm_lk10_S138.txt and S' = mobterm_lk10_S138P.txt (SHA-256 checked), H' = G[X] + S' is rebuilt
from ep2.embed_mobius(11,11,9,5,5,30,5).  The script shows

  A. nu_nhp(H') >= 2: the clean odd-face K4 witness W_F of MOBTERM_LK7 (Lemma F(ii), rows 0,10, columns 0,10),
     re-certified from scratch on H' (no S' edge inside, ep3.k4_structure + ep3.certify), and a local S'-atom found
     by MOBTERM_LK7's greedy ball search, re-certified exactly by census.check_point; the two are asserted to be
     H'-induced and vertex-disjoint.
  B. the local atom census of MOBTERM_LK9 section 2 (balls of radius 2 or 3, at most 40 vertices, around every S'
     vertex, shrunk with mobterm_lk7.shrink): all distinct atoms, each certified, and whether they pairwise meet.
  C. upper bounds by MOBTERM_LK9's lemma: nu_nhp(H') <= 1 + min(|T'|, mu(S')), T' a pruned greedy set such that every
     S'-block of H' - T' is bipartite; and tau_nhp(H') <= 10 + |C| for a vertex cover C of S' (MOBTERM_LK7 section 2).

Imported modules are unchanged.  Run: python3 -IB mobterm_lk17.py > mobterm_lk17.log (timing on stderr).
"""
import hashlib
import sys
import time
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import ep2                  # noqa: E402
import mobterm_lk4          # noqa: E402
import mobterm_lk7 as lk7   # noqa: E402
import mobterm_lk9 as lk9   # noqa: E402
import numpy as np          # noqa: E402
from scipy.optimize import milp, LinearConstraint, Bounds   # noqa: E402

assert __debug__, "run without -O"
K = 11
COVERS = (("S138", "mobterm_lk10_S138.txt", "d84fd57ada907baad15f4e607232a18f99089d5d0df8619cdf2bfcd57ef03420"),
          ("S138P", "mobterm_lk10_S138P.txt", "adb1b33bab178b2f40f9c89e1137bdafe8436e9473c7039c3b17ce2d60683d24"))


def base():
    adjH, idx, closure, place, paths, sites, S0, Dl, _ = ep2.embed_mobius(K, K, 9, 5, 5, 30, 5)
    assert len(sites) == 2473 and S0 == [0, 5] and Dl == [1, 191]
    E = mobterm_lk4.induced_edges(sites, 5, Dl[1])
    assert len(E) == 2583
    return paths, set(sites), E


def host(fn, sha, X, E):
    raw = (HERE / fn).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha
    S = [tuple(map(int, ln.split())) for ln in raw.decode().splitlines()]
    assert len(S) == 138 == len({frozenset(p) for p in S}) and not ({frozenset(p) for p in S} & E)
    assert all(a in X and b in X and a != b for a, b in S)
    nb = defaultdict(set)
    for e in list(E) + [frozenset(p) for p in S]:
        a, b = tuple(e)
        nb[a].add(b)
        nb[b].add(a)
    return S, nb


def vertex_cover(S, Sv):
    vi = {v: i for i, v in enumerate(Sv)}
    Am = np.zeros((len(S), len(Sv)))
    for j, (a, b) in enumerate(S):
        Am[j, vi[a]] = Am[j, vi[b]] = 1
    r = milp(c=np.ones(len(Sv)), constraints=LinearConstraint(Am, lb=1, ub=np.inf), integrality=np.ones(len(Sv)),
             bounds=Bounds(0, 1))
    C = {Sv[i] for i in range(len(Sv)) if r.x[i] > 0.5}
    assert all(a in C or b in C for a, b in S)
    return C


def induced_edges_count(A, nb):
    return sum(len(nb[v] & A) for v in A) // 2


def run(name, fn, sha, paths, X, E, t0):
    S, nb = host(fn, sha, X, E)
    Sset = {frozenset(p) for p in S}
    Sv = sorted({v for p in S for v in p})
    print(f"== {name}: H' = G[X] + S' ({fn}, SHA-256 ok): |S'| = {len(S)}, |E(H')| = {len(E) + len(S)}, "
          f"S' touches {len(Sv)} vertices, max degree {max(len(nb[v]) for v in X)}")

    # A: two disjoint certified witnesses
    WF, used, n_wf, val, al = lk7.clean_witness(paths, S, nb)
    assert not (WF & set(Sv))
    print(f"A. W_F (Lemma F(ii), rows 0,10, columns 0,10): {len(WF)} vertices, {len(used)} H-sites; no S' edge inside "
          f"and no S' vertex in W_F, so H'[W_F] = G[X][W_F]; exactly a K4 subdivision; ep3.certify w.x = {val} > "
          f"alpha_w = {al}")
    atom = None
    for v in Sv:
        for r in (2, 3):
            U = lk7.ball(nb, v, r)
            if len(U) > 40 or U & WF or lk7.certify_exact(U, nb) is None:
                continue
            atom = frozenset(lk7.shrink(U, nb))
            break
        if atom is not None:
            break
    assert atom is not None and not (atom & WF)
    (wv, a), x = lk7.certify_exact(atom, nb)
    assert wv > a
    ns = sum(1 for p in S if p[0] in atom and p[1] in atom)
    assert ns > 0
    print(f"   S'-atom A: {len(atom)} vertices, {induced_edges_count(atom, nb)} edges of H'[A] ({ns} from S'), "
          f"census.check_point: sum x = {wv} > alpha = {a}; A and W_F disjoint")
    print(f"     A = {sorted(atom)}")
    print(f"     x = {[str(x[v]) for v in sorted(atom)]}")
    print(f"     degrees in H'[A]: {sorted(len(nb[v] & atom) for v in atom)}")
    print(f"   => nu_nhp(H') >= 2   [exact computation + paper proof]")
    print(f"   [{name} A {time.time() - t0:.0f} s]", file=sys.stderr, flush=True)

    # B: local atom census
    atoms = {}
    for v in Sv:
        for r in (2, 3):
            U = lk7.ball(nb, v, r)
            if len(U) > 40 or lk7.certify_exact(U, nb) is None:
                continue
            A = frozenset(lk7.shrink(U, nb))
            if A not in atoms:
                (wa, aa), _ = lk7.certify_exact(A, nb)
                assert wa > aa and any(p[0] in A and p[1] in A for p in S)
                atoms[A] = (wa, aa)
            break
    atom_list = sorted(atoms, key=lambda A: (len(A), sorted(A)))
    assert atom in atoms
    pair = all(A & B for A in atom_list for B in atom_list)
    print(f"B. local census (balls of radius 2/3, <= 40 vertices, around all {len(Sv)} S' vertices, shrunk): "
          f"{len(atom_list)} distinct certified S'-atoms, sizes {[len(A) for A in atom_list]}; pairwise intersect: "
          f"{pair}; meeting W_F: {sum(1 for A in atom_list if A & WF)}")
    common = frozenset.intersection(*atom_list)
    print(f"   vertices common to all atoms: {sorted(common)}")
    print(f"   [{name} B {time.time() - t0:.0f} s]", file=sys.stderr, flush=True)

    # C: upper bounds
    nbad = len(lk9.bad_blocks(X, nb, Sset))
    Tp = lk9.odd_s_transversal(X, nb, Sset)
    M = lk9.matching_number(S, Sv)
    ub = 1 + min(len(Tp), len(M))
    C = vertex_cover(S, Sv)
    print(f"C. non-bipartite blocks of H' containing an S' edge: {nbad}; pruned greedy T' (every S'-block of H' - T' "
          f"bipartite, checked): |T'| = {len(Tp)}; matching number mu(S') = {len(M)} (matching checked)")
    print(f"   => nu_nhp(H') <= 1 + {min(len(Tp), len(M))} = {ub}   [paper proof (MOBTERM_LK9 section 1) + exact computation]")
    print(f"   T' = {sorted(Tp)}")
    print(f"   vertex cover C of S' with |C| = {len(C)} (MILP, checked): tau_nhp(H') <= 10 + {len(C)} = {10 + len(C)}")
    print(f"   summary {name}: 2 <= nu_nhp(H') <= {ub}, 2 <= tau_nhp(H') <= {10 + len(C)}")
    print(f"   [{name} C {time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
    return atom, ub


def main():
    t0 = time.time()
    paths, X, E = base()
    print(f"G[X]: |X| = {len(X)}, |E(G[X])| = {len(E)}")
    got = {}
    for name, fn, sha in COVERS:
        got[name] = run(name, fn, sha, paths, X, E, t0)
    same = got["S138"][0] == got["S138P"][0]
    print(f"The A-atom is the same vertex set for both covers: {same}")
    print("ALL CHECKS PASSED")
    print(f"time {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
