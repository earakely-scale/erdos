"""MOBTERM_LK7 (Erdős #530, BOUND P9aq, t-9ec5493e0a): nu_nhp of the L=11 final graph H = G[X] + S.

H is rebuilt from ep2.embed_mobius(11,11,9,5,5,30,5) (the core of MOBTERM_LK6) plus the 187 rule-4 No edges in
mobterm_lk6_S_L11.txt (SHA-256 checked).  The script shows nu_nhp(H) >= 2 with exact certificates:

  A. a clean odd-face K4 witness W_F: MOBTERM_TAU6 Lemma F(ii) on rows 0, 10 and columns 0, 10, routed in G[X].
     H[W_F] has no S edge, so H[W_F] = G[X][W_F] is exactly the K4 subdivision; ep3.certify gives
     x in the clique/odd-hole polytope with w.x > alpha_w.
  B. local non-h-perfect induced subgraphs inside the S region (no odd-K4 structure needed): small balls of H,
     shrunk until no one-vertex deletion keeps a w = 1 certificate, each certified exactly by census.check_point (all cliques, all induced odd
     holes, brute-force alpha_w, rational x).
  C. a greedy packing of pairwise disjoint certified atoms, all disjoint from W_F (the packing size is a lower
     bound on nu_nhp(H)).
  D. an upper bound tau_nhp(H) <= 10 + |C| for a vertex cover C of S (G[X]-T-C is an induced subgraph of the
     h-perfect G[X]-T of MOBTERM_TAU2 section 1).

Imported modules are unchanged.  Run: python3 -IB mobterm_lk7.py > mobterm_lk7.log (timing on stderr).
"""
import hashlib
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import census          # noqa: E402
import ep2             # noqa: E402
import ep3             # noqa: E402
import mobterm_lk4     # noqa: E402
import mobterm_tau6    # noqa: E402
import numpy as np     # noqa: E402
from scipy.optimize import linprog, milp, LinearConstraint, Bounds   # noqa: E402

assert __debug__, "run without -O"
K = 11
S_SHA = "8c569961fe2db85589b4abc69efa2efc89bdb697f43dce506d8e6f66637dd0bd"


def build():
    adjH, idx, closure, place, paths, sites, S0, Dl, _ = ep2.embed_mobius(K, K, 9, 5, 5, 30, 5)
    assert len(sites) == 2473 and S0 == [0, 5] and Dl == [1, 191]
    E = mobterm_lk4.induced_edges(sites, 5, Dl[1])
    assert len(E) == 2583
    raw = (HERE / "mobterm_lk6_S_L11.txt").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == S_SHA
    S = [tuple(map(int, ln.split())) for ln in raw.decode().splitlines()]
    assert len(S) == 187 and not ({frozenset(p) for p in S} & E)
    X = set(sites)
    assert all(a in X and b in X for a, b in S)
    nb = defaultdict(set)
    for e in list(E) + [frozenset(p) for p in S]:
        a, b = tuple(e)
        nb[a].add(b)
        nb[b].add(a)
    return adjH, idx, closure, place, paths, X, E, S, nb


def clean_witness(paths, S, nb):
    _, hp, used = mobterm_tau6.family_boundary(K, 0, K - 1)
    U = set()
    for p in hp.values():
        for u, v in zip(p, p[1:]):
            U |= set(paths[(min(u, v), max(u, v))])
    assert not any(a in U and b in U for a, b in S)          # no S edge inside: H[U] = G[X][U]
    sub = {v: nb[v] & U for v in U}
    br, P = ep3.k4_structure(sub)                            # H[U] is exactly a K4 subdivision
    adj, Q, lab = ep3.relabel(br, P)
    cert = ep3.certify(adj, Q)
    assert cert is not None
    B, x, w, val, al = cert
    assert val > al
    return U, sorted(used), len(adj), val, al


def lp_gap(U, nb, w):
    U = sorted(U)
    sub = {v: nb[v] & set(U) for v in U}
    ix = {v: i for i, v in enumerate(U)}
    rows, b = [], []
    for C in census.max_cliques(U, sub):
        r = np.zeros(len(U))
        r[[ix[v] for v in C]] = 1
        rows.append(r)
        b.append(1)
    for C in census.holes(U, sub, len(U)):
        if len(C) % 2:
            r = np.zeros(len(U))
            r[[ix[v] for v in C]] = 1
            rows.append(r)
            b.append((len(C) - 1) / 2)
    res = linprog(-np.array([float(w[v]) for v in U]), A_ub=np.array(rows), b_ub=b, bounds=(0, 1), method="highs")
    assert res.status == 0
    return -res.fun, census.alpha_w(U, sub, w), dict(zip(U, res.x))


def certify_exact(U, nb):
    """Exact certificate for w = 1 on G[U]: rationalise the LP optimum and recheck with census.check_point."""
    w = {v: 1 for v in U}
    val, a, xf = lp_gap(U, nb, w)
    if val <= a + 1e-7:
        return None
    for den in (3, 6, 12, 60):
        x = {v: Fraction(round(xf[v] * den), den) for v in U}
        try:
            got = census.check_point(sorted(U), {v: nb[v] & set(U) for v in U}, x, w)
        except AssertionError:
            continue
        return got, x
    return None


def ball(nb, v, r):
    B, fr = {v}, {v}
    for _ in range(r):
        fr = {u for y in fr for u in nb[y]} - B
        B |= fr
    return B


def shrink(U, nb):
    """Delete vertices while a certificate survives; return a set from which no single deletion keeps one."""
    U = set(U)
    changed = True
    while changed:
        changed = False
        for v in sorted(U):
            if certify_exact(U - {v}, nb) is not None:
                U.discard(v)
                changed = True
    assert all(certify_exact(U - {v}, nb) is None for v in U)
    return U


def main():
    t0 = time.time()
    adjH, idx, closure, place, paths, X, E, S, nb = build()
    tri = {frozenset((a, b, c)) for a in nb for b in nb[a] for c in nb[a] & nb[b]}
    print(f"H = G[X] + S: |X| = {len(X)}, |E(G[X])| = {len(E)}, |S| = {len(S)} (SHA-256 ok), |E(H)| = "
          f"{len(E) + len(S)}, triangles {len(tri)}, max degree {max(len(nb[v]) for v in X)}")
    site_of = {place[h]: h for h in place}
    Sv = sorted({v for p in S for v in p})
    rows_cols = sorted({divmod(site_of[v], K) for v in Sv if v in site_of})
    print(f"  S touches {len(Sv)} vertices; S-sites span rows {min(r for r, _ in rows_cols)}..{max(r for r, _ in rows_cols)}, "
          f"columns {min(c for _, c in rows_cols)}..{max(c for _, c in rows_cols)}")

    # A
    WF, used, n_wf, val, al = clean_witness(paths, S, nb)
    print(f"A. clean witness W_F (Lemma F(ii), rows 0,10, columns 0,10): {len(WF)} vertices, {len(used)} H-sites; "
          f"no S edge inside, H[W_F] is exactly an odd-face K4 subdivision; ep3.certify: w.x = {val} > alpha_w = {al}")
    assert not (WF & set(Sv))

    # B, C
    atoms = []
    taken = set(WF)
    for v in Sv:
        if v in taken:
            continue
        for r in (2, 3):
            U = ball(nb, v, r)
            if len(U) > 40 or U & taken:
                continue
            if certify_exact(U, nb) is None:
                continue
            A = shrink(U, nb)
            (wv, a), x = certify_exact(A, nb)
            assert not A & taken
            atoms.append((A, wv, a, x))
            taken |= A
            break
    print(f"B/C. {len(atoms)} pairwise disjoint non-h-perfect induced subgraphs of H, all disjoint "
          f"from W_F, each certified by census.check_point (w = 1, x rational):")
    for i, (A, wv, a, x) in enumerate(atoms):
        assert sum(1 for p in S if p[0] in A and p[1] in A) > 0      # every atom uses S edges
        dens = sorted({q.denominator for q in x.values()})
        ne = sum(len(nb[v] & A) for v in A) // 2
        print(f"  atom {i}: {len(A)} vertices, {ne} edges ({sum(1 for p in S if p[0] in A and p[1] in A)} from S), "
              f"sum x = {wv} > alpha = {a}, denominators {dens}; vertices {sorted(A)}")
        print(f"     x = {[str(x[v]) for v in sorted(A)]}")
        sub = {v: nb[v] & A for v in A}
        degs = sorted(len(sub[v]) for v in A)
        print(f"     degrees in H[A]: {degs}")
        if degs.count(3) == 4 and set(degs) <= {2, 3}:
            br, P = ep3.k4_structure(sub)
            lens = sorted(len(p) - 1 for p in P.values())
            print(f"     H[A] is a K4 subdivision, branch vertices {br}, path lengths {lens}")
    nu_lb = 1 + len(atoms)
    print(f"  => nu_nhp(H) >= {nu_lb}  (W_F and the atoms are pairwise disjoint induced non-h-perfect subgraphs)")

    # D
    vi = {v: i for i, v in enumerate(Sv)}
    Am = np.zeros((len(S), len(Sv)))
    for j, (a, b) in enumerate(S):
        Am[j, vi[a]] = Am[j, vi[b]] = 1
    r = milp(c=np.ones(len(Sv)), constraints=LinearConstraint(Am, lb=1, ub=np.inf), integrality=np.ones(len(Sv)),
             bounds=Bounds(0, 1))
    C = {Sv[i] for i in range(len(Sv)) if r.x[i] > 0.5}
    assert all(a in C or b in C for a, b in S)
    print(f"D. a vertex cover C of S with |C| = {len(C)} (checked): tau_nhp(H) <= 10 + {len(C)} = {10 + len(C)}; "
          f"tau_nhp(H) >= nu_nhp(H) >= {nu_lb}")
    print("ALL CHECKS PASSED")
    print(f"time {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
