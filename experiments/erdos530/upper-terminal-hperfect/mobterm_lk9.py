"""MOBTERM_LK9 (Erdős #530, BOUND P9at, t-96499a31f4): bounds on nu_nhp(H) and tau_nhp(H) for the L=11 host
H = G[X] + S of MOBTERM_LK6/LK7 (X = ep2.embed_mobius(11,11,9,5,5,30,5), S = mobterm_lk6_S_L11.txt).

  A. Upper bound on nu_nhp(H) [paper proof + exact computation].  Call a non-h-perfect induced subgraph H[W]
     type 1 if H[W] has an odd cycle using G[X] edges only, type 2 otherwise.  Bipartite graphs are h-perfect, so
     H[W] has an odd cycle; for type 2 every odd cycle of H[W] uses an S edge.  By EP2 section 2 any two odd cycles
     of G[X] meet, so two type-1 witnesses meet.  Let T' be a vertex set such that every block (2-connected
     component) of H - T' that contains an S edge is bipartite.  A type-2 witness W avoiding T' would hold an odd
     cycle with an S edge inside H - T'; a cycle lies in one block, which then contains an S edge and is
     non-bipartite: contradiction.  So every type-2 witness meets T' and nu_nhp(H) <= 1 + |T'|.
     Also every type-2 witness contains an S edge, so nu_nhp(H) <= 1 + mu(S) (matching number of S).
  B. Lower bound on nu_nhp(H) [exact computation]: atoms (small certified non-h-perfect induced subgraphs) from
     balls of H around every S vertex, shrunk as in mobterm_lk7, plus W_F; a MILP picks a maximum pairwise
     disjoint subfamily, and disjointness is asserted.
  C. Lower bound on tau_nhp(H) [exact computation]: any T with H - T h-perfect meets every certified witness,
     so tau_nhp(H) >= min hitting set of the certified family (HiGHS MILP optimum, gap 0; the returned set is
     checked to hit every witness).  The family is the 124 distinct clean Lemma F witnesses plus the S-atoms.
Imports (ep2, ep3, census, mobterm_lk4, mobterm_tau6, mobterm_lk7) are unchanged.
Run: python3 -IB mobterm_lk9.py > mobterm_lk9.log (timing on stderr).
"""
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import ep3                  # noqa: E402
import mobterm_lk7 as lk7   # noqa: E402
import mobterm_tau6 as t6   # noqa: E402
import numpy as np          # noqa: E402
from scipy.optimize import milp, LinearConstraint, Bounds   # noqa: E402

assert __debug__, "run without -O"


def blocks(V, nb):
    """Biconnected components (as edge lists) of the graph nb restricted to V; iterative Hopcroft-Tarjan."""
    disc, low, out, t = {}, {}, [], 0
    for r in sorted(V):
        if r in disc:
            continue
        disc[r] = low[r] = t
        t += 1
        st = [(r, None, iter(sorted(nb[r] & V)))]
        es = []
        while st:
            u, p, it = st[-1]
            for v in it:
                if v == p:
                    continue
                if v not in disc:
                    disc[v] = low[v] = t
                    t += 1
                    es.append((u, v))
                    st.append((v, u, iter(sorted(nb[v] & V))))
                    break
                if disc[v] < disc[u]:
                    es.append((u, v))
                    low[u] = min(low[u], disc[v])
            else:
                st.pop()
                if p is not None:
                    low[p] = min(low[p], low[u])
                    if low[u] >= disc[p]:
                        comp = []
                        while True:
                            e = es.pop()
                            comp.append(e)
                            if e == (p, u):
                                break
                        out.append(comp)
    return out


def bipartite(edges):
    nb = {}
    for a, b in edges:
        nb.setdefault(a, []).append(b)
        nb.setdefault(b, []).append(a)
    col = {}
    for s in nb:
        if s in col:
            continue
        col[s] = 0
        st = [s]
        while st:
            u = st.pop()
            for v in nb[u]:
                if v not in col:
                    col[v] = 1 - col[u]
                    st.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def bad_blocks(V, nb, Sset):
    return [B for B in blocks(V, nb) if any(frozenset(e) in Sset for e in B) and not bipartite(B)]


def odd_s_transversal(X, nb, Sset):
    """Greedy T' with every S-containing block of H - T' bipartite, then pruned to be inclusion-minimal."""
    T = set()
    while True:
        bad = bad_blocks(X - T, nb, Sset)
        if not bad:
            break
        score = {}
        for B in bad:
            for e in B:
                if frozenset(e) in Sset:
                    for v in e:
                        score[v] = score.get(v, 0) + 1
        T.add(max(sorted(score), key=lambda v: score[v]))
    for v in sorted(T):
        if not bad_blocks(X - (T - {v}), nb, Sset):
            T.discard(v)
    assert not bad_blocks(X - T, nb, Sset)
    return T


def matching_number(S, Sv):
    vi = {v: i for i, v in enumerate(Sv)}
    A = np.zeros((len(Sv), len(S)))
    for j, (a, b) in enumerate(S):
        A[vi[a], j] = A[vi[b], j] = 1
    r = milp(c=-np.ones(len(S)), constraints=LinearConstraint(A, ub=1), integrality=np.ones(len(S)), bounds=Bounds(0, 1))
    M = [S[j] for j in range(len(S)) if r.x[j] > 0.5]
    assert len({v for e in M for v in e}) == 2 * len(M)
    return M


def ilp(fam, U, pack):
    ui = {v: i for i, v in enumerate(U)}
    A = np.zeros((len(U), len(fam)))
    for j, W in enumerate(fam):
        for v in W:
            A[ui[v], j] = 1
    if pack:   # max disjoint subfamily
        r = milp(c=-np.ones(len(fam)), constraints=LinearConstraint(A, ub=1), integrality=np.ones(len(fam)),
                 bounds=Bounds(0, 1))
        return [j for j in range(len(fam)) if r.x[j] > 0.5]
    # min hitting set over vertices
    r = milp(c=np.ones(len(U)), constraints=LinearConstraint(A.T, lb=1), integrality=np.ones(len(U)), bounds=Bounds(0, 1))
    assert r.status == 0
    return [U[i] for i in range(len(U)) if r.x[i] > 0.5], r


def lemma_f_witnesses(paths, S, nb):
    """Every MOBTERM_TAU6 Lemma F witness (F(ii) boundary rows r1<r2; F(i) mirror rows r, 10-r, columns c1<c2),
    routed in G[X]; kept if no S edge has both ends inside (then H[U] = G[X][U]) and H[U] is exactly a K4
    subdivision certified by ep3.certify (w.x > alpha_w)."""
    K = lk7.K
    specs = [("ii", r1, r2) for r1 in range(K) for r2 in range(r1 + 1, K)]
    specs += [("i", r, c1, c2) for r in range((K - 1) // 2) for c1 in range(K) for c2 in range(c1 + 1, K)]
    out, n_unclean, n_fail = [], 0, 0  # identical vertex sets are kept once
    for sp in specs:
        _, hp, _ = t6.family_boundary(K, sp[1], sp[2]) if sp[0] == "ii" else t6.family_mirror(K, *sp[1:])
        U = set()
        for p in hp.values():
            for u, v in zip(p, p[1:]):
                U |= set(paths[(min(u, v), max(u, v))])
        if any(a in U and b in U for a, b in S):
            n_unclean += 1
            continue
        try:
            br, P = ep3.k4_structure({v: nb[v] & U for v in U})
            adj, Q, _ = ep3.relabel(br, P)
            cert = ep3.certify(adj, Q)
        except AssertionError:
            cert = None
        if cert is None or not cert[3] > cert[4]:
            n_fail += 1
            continue
        if frozenset(U) not in {W for _, W in out}:
            out.append((sp, frozenset(U)))
    return specs, out, n_unclean, n_fail


def fam_ok(LF, WF):
    return len({U for _, U in LF}) == len(LF) and LF[[U for _, U in LF].index(frozenset(WF))]


def main():
    t0 = time.time()
    adjH, idx, closure, place, paths, X, E, S, nb = lk7.build()
    Sset = {frozenset(p) for p in S}
    Sv = sorted({v for p in S for v in p})
    print(f"H = G[X] + S: |X| = {len(X)}, |E(G[X])| = {len(E)}, |S| = {len(S)}, S touches {len(Sv)} vertices")

    # A
    Tp = odd_s_transversal(X, nb, Sset)
    M = matching_number(S, Sv)
    nbad = len(bad_blocks(X, nb, Sset))
    print(f"A. non-bipartite blocks of H containing an S edge: {nbad}; greedy+pruned T' with every S-block of H - T' "
          f"bipartite: |T'| = {len(Tp)} (checked); matching number of S: {len(M)}")
    nu_ub = 1 + min(len(Tp), len(M))
    print(f"   => nu_nhp(H) <= 1 + {min(len(Tp), len(M))} = {nu_ub}   [paper proof + exact computation]")
    print(f"   T' = {sorted(Tp)}")
    print(f"   [{time.time() - t0:.0f} s]", file=sys.stderr)

    # B
    WF, used, n_wf, val, al = lk7.clean_witness(paths, S, nb)
    print(f"B. W_F (Lemma F(ii), rows 0,10, columns 0,10): {len(WF)} vertices, ep3.certify w.x = {val} > {al}")
    atoms = {}
    for n_done, v in enumerate(Sv):
        if n_done % 20 == 0:
            print(f"   ball {n_done}/{len(Sv)}, atoms {len(atoms)} [{time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
        for r in (2, 3):
            U = lk7.ball(nb, v, r)
            if len(U) > 40 or lk7.certify_exact(U, nb) is None:
                continue
            A = frozenset(lk7.shrink(U, nb))
            if A not in atoms:
                (wv, a), x = lk7.certify_exact(A, nb)
                assert wv > a
                atoms[A] = (wv, a)
            break
    print(f"   [{time.time() - t0:.0f} s]", file=sys.stderr)
    specs, LF, n_unclean, n_fail = lemma_f_witnesses(paths, S, nb)
    assert frozenset(WF) in {U for _, U in LF}
    print(f"   Lemma F witnesses: {len(specs)} specs; {n_unclean} contain an S edge (dropped), {n_fail} not certified, "
          f"{len(LF)} distinct clean certified vertex sets (k4_structure + ep3.certify), W_F among them")
    assert fam_ok(LF, WF)
    atom_list = sorted(atoms, key=lambda A: (len(A), sorted(A)))
    for A in atom_list:
        assert any(p[0] in A and p[1] in A for p in S)
    fam = [frozenset(WF)] + [U for _, U in LF if U != frozenset(WF)] + atom_list
    assert len(fam) == len(LF) + len(atom_list) and not set(fam[:len(LF)]) & set(atom_list)
    sizes = [len(A) for A in atom_list]
    print(f"   {len(atoms)} distinct certified S-atoms (census.check_point, w = 1, rational x); sizes {sizes}")
    inter = [[int(bool(A & B)) for B in atom_list] for A in atom_list]
    print(f"   atoms pairwise intersect: {all(all(r) for r in inter)}; atoms meeting no clean Lemma F witness: "
          f"{sum(1 for A in atom_list if not any(A & U for _, U in LF))}")
    Uall = sorted(set().union(*fam))
    P = ilp(fam, Uall, True)
    for i in P:
        for j in P:
            assert i == j or not (fam[i] & fam[j])
    print(f"   maximum pairwise disjoint subfamily (MILP): {len(P)} witnesses (disjointness asserted), "
          f"W_F included: {0 in P}")
    for i in P:
        if i >= len(LF):
            print(f"     S-atom size {len(fam[i])}: {sorted(fam[i])}")
        else:
            print(f"     clean Lemma F witness, {len(fam[i])} vertices")
    nu_lb = len(P)
    print(f"   => nu_nhp(H) >= {nu_lb}   [exact computation]")

    # C
    T, r = ilp(fam, Uall, False)
    assert all(W & set(T) for W in fam)
    Tc, _ = ilp(fam[:len(LF)], sorted(set().union(*fam[:len(LF)])), False)
    print(f"C. minimum hitting set of the {len(LF)} clean Lemma F witnesses alone: {len(Tc)}")
    print(f"   minimum hitting set of all {len(fam)} certified witnesses (MILP, optimal, mip_gap {r.mip_gap}): "
          f"{len(T)} vertices, hitting asserted: {sorted(T)}")
    tau_lb = len(T)
    assert tau_lb >= nu_lb
    print(f"   => tau_nhp(H) >= {tau_lb}   [exact computation]")
    print(f"SUMMARY: {nu_lb} <= nu_nhp(H) <= {nu_ub};  {tau_lb} <= tau_nhp(H) <= 97")
    print("ALL CHECKS PASSED")
    print(f"time {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
