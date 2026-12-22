"""FRACCOVER (Erdos #530, BOUND P9j, t-683a357ca1): fractional nhp cover of EP2's Moebius hosts G[X].

For k = 3, 5, 7 (the hosts ep2.embed_mobius(k, k, 9, 5, 5, 30, 5) of EP2 Part 2 / MOBTERM):
  * witnesses = EP2's family (ep2.family(k, k), lifted to G[X]) plus, at k = 3, MOBTERM's nine masks;
  * the packing LP  max sum lam_A, sum_{A ni v} lam_A <= 1  is solved by HiGHS, rounded to rationals and
    re-verified in exact arithmetic (Fraction), giving a certified lower bound on tau*_nhp(G[X]);
    every witness in the packing's support is certified non-h-perfect by ep3.check_atom_full
    (all odd holes, exact w.x = alpha_w + 1);
  * the covering LP over the same witnesses is solved and verified exactly (tau_f of the witness family);
  * the FRACCOVER.md section 2 cover y = 1/2 on the first interior vertex of each closure path (total k/2)
    is checked on every witness, together with its hypothesis "every witness contains >= 2 whole closure paths";
  * criterion 3: at k = 3 every one of the 63 odd-K4 subdivisions must be certified (a missing certificate fails),
    and the exact LP values 9/8, 8/5, 109/49 are asserted (packing = cover);
  * on EP4's all-odd-k hosts (ep4.build, k = 3..15) the incidence bound behind FRACCOVER.md section 4's
    linear lower bound: over the m*C(k,2) column members (m = (k-1)/2 loops, C(k,2) column pairs) every site
    lies in at most C(k,2) + m*(k-1) members, so uniform weight gives an exact packing >= m k / (k + 2m).
Run: python3 -B fraccover.py > fraccover.log   (deterministic; timings on stderr only)
Run: python3 -B fraccover.py > fraccover.log   (deterministic; timings on stderr only)
"""
import sys
import time
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import numpy as np                                 # noqa: E402
from scipy.optimize import linprog                 # noqa: E402
from scipy.sparse import lil_matrix                # noqa: E402
import ep                                          # noqa: E402
import ep2                                         # noqa: E402
import ep3                                         # noqa: E402
import ep4                                         # noqa: E402

MASKS = [0x73f8, 0x6de6, 0x6f17, 0x3c7d, 0x726f, 0x4adf, 0x49bf, 0x16df, 0x2d7b]   # mobterm_k3masks.py
DEN = 10 ** 6
EXPECT = {3: Fraction(9, 8), 5: Fraction(8, 5), 7: Fraction(109, 49)}   # exact LP values asserted (criterion 3)


def rat(x):
    return Fraction(x).limit_denominator(DEN)


def lp(n, atoms):
    m = len(atoms)
    A = lil_matrix((m, n))
    for i, at in enumerate(atoms):
        for v in at:
            A[i, v] = 1
    A = A.tocsr()
    rp = linprog(c=-np.ones(m), A_ub=A.T.tocsr(), b_ub=np.ones(n), bounds=(0, None), method="highs")
    rc = linprog(c=np.ones(n), A_ub=-A, b_ub=-np.ones(m), bounds=(0, None), method="highs")
    assert rp.status == 0 and rc.status == 0
    # exact packing: round, then scale by the max exact load so it is feasible
    lam = [rat(max(t, 0.0)) for t in rp.x]
    load = [Fraction(0)] * n
    for i, at in enumerate(atoms):
        if lam[i]:
            for v in at:
                load[v] += lam[i]
    mx = max(load)
    if mx > 1:
        lam = [t / mx for t in lam]
    load = [Fraction(0)] * n
    for i, at in enumerate(atoms):
        if lam[i]:
            for v in at:
                load[v] += lam[i]
    assert max(load) <= 1 and min(lam) >= 0
    low = sum(lam)
    # exact cover: round, then scale up by the worst exact coverage
    y = [rat(max(t, 0.0)) for t in rc.x]
    cov = min(sum(y[v] for v in at) for at in atoms)
    assert cov > 0
    if cov < 1:
        y = [t / cov for t in y]
    assert all(sum(y[v] for v in at) >= 1 for at in atoms) and min(y) >= 0
    up = sum(y)
    assert low <= up
    return low, up, lam, y, rp.fun, rc.fun


def main():
    for k in (3, 5, 7):
        t0 = time.time()
        adjH, idx, closure, place, paths, sites, S, Dl, tries = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
        ix = {p: i for i, p in enumerate(sites)}
        hadj = ep.host_adj(sites, S, Dl)
        n = len(sites)
        assert all(len(P) % 2 == 0 for P in paths.values())               # odd lengths
        assert not any(hadj[u] & hadj[v] for u in range(n) for v in range(u + 1, n) if hadj[u] >> v & 1)
        cl = sorted(closure)
        assert len(cl) == k and all(c in paths for c in cl)
        interior = {c: [ix[p] for p in paths[c][1:-1]] for c in cl}
        assert all(len(interior[c]) >= 4 for c in cl)
        wits = {}
        for V, Ed in ep2.family(k, k):
            U = {place[v] for v in V}
            for e in Ed:
                u, v = sorted(e)
                U |= set(paths[(u, v)])
            wits[tuple(sorted(ix[p] for p in U))] = "family"
        if k == 3:
            E = sorted(paths)
            for m in MASKS:
                U = set()
                for b, e in enumerate(E):
                    if m >> b & 1:
                        U |= set(paths[e])
                wits.setdefault(tuple(sorted(ix[p] for p in U)), "mask")
        if k == 3:                                 # every K4-subdivision subgraph of H = M(3,3), exhaustively
            E = sorted(paths)
            allk4 = set()
            for m in range(1, 1 << len(E)):
                Es = [E[b] for b in range(len(E)) if m >> b & 1]
                deg = {}
                for u, v in Es:
                    deg[u] = deg.get(u, 0) + 1
                    deg[v] = deg.get(v, 0) + 1
                if len(Es) != len(deg) + 2 or sorted(set(deg.values()) | {2}) not in ([2], [2, 3]) \
                        or sum(1 for d in deg.values() if d == 3) != 4:
                    continue
                U = set()
                for e in Es:
                    U |= set(paths[e])
                vs = tuple(sorted(ix[p] for p in U))
                nb = {v: {u for u in vs if hadj[v] >> u & 1} for v in vs}
                try:
                    br, P = ep3.k4_structure(nb)               # connected K4 subdivision (asserts otherwise)
                except (AssertionError, StopIteration):
                    continue
                if all((len(P[(a, b)]) + len(P[(b, c)]) + len(P[(a, c)]) - 3) % 2 == 1
                       for a, b, c in ep3.TRIPLES):
                    allk4.add(vs)
            allk4 = sorted(allk4)
            assert set(wits) <= set(allk4)
            cert_all = []
            for vs in allk4:
                typ, lens, cert = ep3.check_atom_full(sites, S, Dl, vs, hadj, holes_check=True)
                assert cert is not None and cert[3] == cert[4] + 1      # a missing certificate fails
                cert_all.append(vs)
            assert len(allk4) == 63 and len(cert_all) == 63
            lo3, _, lam3, _, _, _ = lp(n, cert_all)
            _, up3, _, y3, _, _ = lp(n, allk4)
            assert lo3 == up3 == Fraction(9, 8)
            ncl3 = [sum(1 for c in cl if set(interior[c]) <= set(at)) for at in allk4]
            assert min(ncl3) >= 2
            ex3 = (len(allk4), len(cert_all), lo3, up3, y3, min(ncl3), max(ncl3))
        atoms = sorted(wits)
        # hypothesis of the section-2 cover, and the cover itself
        ncl = [sum(1 for c in cl if set(interior[c]) <= set(at)) for at in atoms]
        part = [sum(1 for c in cl if set(interior[c]) & set(at)) for at in atoms]
        assert ncl == part and min(ncl) >= 2                     # closure paths enter whole, >= 2 of them
        ycov = {interior[c][0]: Fraction(1, 2) for c in cl}
        assert all(sum(ycov.get(v, 0) for v in at) >= 1 for at in atoms)
        low, up, lam, y, fp, fc = lp(n, atoms)
        assert low == up == EXPECT[k]
        supp = [atoms[i] for i in range(len(atoms)) if lam[i]]
        tc = time.time()
        for at in supp:
            typ, lens, cert = ep3.check_atom_full(sites, S, Dl, at, hadj, holes_check=True)
            assert cert is not None and cert[3] == cert[4] + 1
        print(f"k={k}: certify {len(supp)} atoms {time.time() - tc:.1f} s, total {time.time() - t0:.1f} s",
              file=sys.stderr)
        print(f"## k = L = {k}: n = {n}, {len(atoms)} witnesses "
              f"({sum(1 for a in atoms if wits[a] == 'family')} family"
              + (f", {sum(1 for a in atoms if wits[a] == 'mask')} new from the MOBTERM masks" if k == 3 else "") + ")")
        print(f"  closure paths per witness: min {min(ncl)}, max {max(ncl)}; every closure path met is contained whole")
        print(f"  section-2 cover y = 1/2 on {sorted(sites[v] for v in ycov)} (total {Fraction(k, 2)}) "
              f"covers every witness")
        print(f"  packing LP (HiGHS, numerical) {-fp:.6f}; exact feasible packing sum = {low} = {float(low):.6f}, "
              f"support {len(supp)} witnesses, all certified by ep3.check_atom_full")
        print(f"  covering LP (HiGHS, numerical) {fc:.6f}; exact feasible cover sum = {up} = {float(up):.6f}")
        if low == up:
            print(f"  => tau_f(witness family) = {low} exactly (LP duality)")
        print(f"  => {low} <= tau*_nhp(G[X]) <= {Fraction(k, 2)}")
        print(f"  packing support (weight: size): "
              + ", ".join(f"{lam[i]}:{len(atoms[i])}" for i in range(len(atoms)) if lam[i]))
        print(f"  cover support (site: weight): "
              + ", ".join(f"{sites[v]}:{y[v]}" for v in range(n) if y[v]))
        if k == 3:
            na, nc, lo3, up3, y3, c0, c1 = ex3
            print(f"  exhaustive k=3: {na} odd-K4 subdivisions of G[X] (all lifts of K4-subdivision subgraphs of H, "
                  f"{c0}..{c1} closure paths each), {nc} certified non-h-perfect by ep3.check_atom_full")
            print(f"  exact packing LP over the {nc} certified: {lo3} = {float(lo3):.6f}")
            print(f"  exact covering LP over all {na} odd-K4 subdivisions: {up3} = {float(up3):.6f}"
                  f"  (support: " + ", ".join(f"{sites[v]}:{y3[v]}" for v in range(n) if y3[v]) + ")")
            print(f"  => {lo3} <= tau*_nhp(G[X]) <= {up3}")
        print()
    ep4_incidence(range(3, 16, 2))


def ep4_incidence(ks):
    """Section 4: incidence bound for the column members on EP4's explicit hosts."""
    print("## EP4 hosts (ep4.build): column-member incidence, uniform fractional packing")
    for k in ks:
        adj, idx, closure, place, paths, S, Dl, info, _ = ep4.build(k)
        X, deg = ep4.fast_check(paths, place, S, Dl)
        m, pairs = (k - 1) // 2, [(c1, c2) for c1 in range(k) for c2 in range(c1 + 1, k)]
        key = lambda u, v: (u, v) if u < v else (v, u)               # noqa: E731
        cnt, nmem = {}, 0
        for a in range(m):
            b = k - 1 - a
            loop = [key(idx(r, c), idx(r, c + 1)) for r in (a, b) for c in range(k - 1)]
            loop += [key(idx(a, k - 1), idx(b, 0)), key(idx(b, k - 1), idx(a, 0))]
            for c1, c2 in pairs:
                E = loop + [key(idx(r, c), idx(r + 1, c)) for c in (c1, c2) for r in range(a, b)]
                assert all(e in paths for e in E)
                U = set()
                for e in E:
                    U |= set(paths[e])
                assert U <= set(X)
                for p in U:
                    cnt[p] = cnt.get(p, 0) + 1
                nmem += 1
        assert nmem == m * len(pairs)
        bound = len(pairs) + m * (k - 1)                                 # P(site) <= 1/m + 2/k
        assert max(cnt.values()) <= bound
        val = Fraction(nmem, max(cnt.values()))
        closed = Fraction(m * k, k + 2 * m)
        assert val >= closed == Fraction(nmem, bound)
        print(f"  k={k}: n={len(X)}, {nmem} column members, max site incidence {max(cnt.values())} "
              f"<= C(k,2)+m(k-1) = {bound}; uniform packing {val} >= mk/(k+2m) = {closed} = {float(closed):.4f}; "
              f"k/2 = {Fraction(k, 2)}")


if __name__ == "__main__":
    main()
