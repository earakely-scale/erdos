"""P9k (MOBTERM_TAU section 4 [open], task t-de5bb803b6): exact tau_nhp of the full Moebius hosts
G[X] = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5) for k = 3, 5: tau_nhp = k - 1; k = 7 (--k 7 --batch 5 --target 5): 5 <= tau_nhp <= 6.
See MOBTERM_TAU2.md.

Lower bound (cutting planes): start with no witness; repeatedly take an exact minimum hitting set `hit` of the
witnesses so far over the k^2 H-sites (MILP, ep.solve_pack_cover; enough, by the domination below), delete those
H-vertices from the base graph H = M(k,k), and search H - hit (`batch` times per round) for a K4 subdivision with four
odd faces (seeded random parity-BFS routing, ep2.verify_k4).  Its routed paths span an induced subgraph U of G[X];
ep3.check_atom_full certifies G[U] non-h-perfect (w.x = alpha_w + 1, alpha_w exact).  Stop once the minimum hitting
set has size k - 1.  Then the bound is re-proved WITHOUT the MILP: every vertex of G[X] is a site of H or an interior
vertex of one routed path, and a witness containing an interior vertex of P_uv contains the sites of u and v, so a
hitting set of size <= k-2 may be taken inside the k^2 H-sites; all C(k^2, k-2) such sets are enumerated with
bitmasks and each misses some witness.
Upper bound tau_nhp <= k - 1 is MOBTERM_TAU.md section 4 [paper proof]; its hypotheses are asserted here: odd
routed paths, interiors of degree 2, E(G[X]) = union of path edges, triangle-free, and for each closure path c, with
S = {first interior vertex of every other closure path}, G[X] - S - v is bipartite for every interior v of c.

Deterministic (seed 1); timings on stderr only; refuses to run without assertions.
Run: python3 -B mobterm_tau2.py [--k 3 5 7]
"""
from collections import deque
from itertools import combinations
import argparse
import random
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

import ep                                          # noqa: E402
import ep2                                         # noqa: E402
import ep3                                         # noqa: E402

PATTERNS = []
PAIRS = list(combinations(range(4), 2))
for bits in range(64):
    par = {p: bits >> i & 1 for i, p in enumerate(PAIRS)}
    if all((par[(a, b)] + par[(b, c)] + par[(a, c)]) % 2 == 1 for a, b, c in ep3.TRIPLES):
        PATTERNS.append(par)
assert len(PATTERNS) == 8


def rpath(adj, s, t, par, avoid, rng):
    prev = {(s, 0): None}
    dq = deque([(s, 0)])
    while dq and (t, par) not in prev:
        u, q = dq.popleft()
        nb = list(adj[u])
        rng.shuffle(nb)
        for w in nb:
            st = (w, 1 - q)
            if st in prev:
                continue
            if w == t:
                prev[st] = (u, q)
                continue
            if w in avoid:
                continue
            prev[st] = (u, q)
            dq.append(st)
    if (t, par) not in prev:
        return None
    P = [(t, par)]
    while prev[P[-1]] is not None:
        P.append(prev[P[-1]])
    P = [v for v, _ in reversed(P)]
    return P if len(set(P)) == len(P) else None


def find_k4(adj, tries, rng):
    vs = [v for v in adj if len(adj[v]) >= 3]
    for _ in range(tries):
        if len(vs) < 4:
            return None
        br = rng.sample(vs, 4)
        par = rng.choice(PATTERNS)
        order = PAIRS[:]
        rng.shuffle(order)
        used = set(br)
        paths = {}
        ok = True
        for (i, j) in order:
            P = rpath(adj, br[i], br[j], par[(i, j)], used, rng)
            if P is None or len(P) < 2:
                ok = False
                break
            paths[(i, j)] = P
            used |= set(P)
        if not ok:
            continue
        r = ep2.verify_k4(adj, paths)
        if r:
            return r
    return None


def bipartite(vs, nbrs):
    col = {}
    for s0 in sorted(vs):
        if s0 in col:
            continue
        col[s0] = 0
        dq = deque([s0])
        while dq:
            u = dq.popleft()
            for w in nbrs[u]:
                if w not in vs:
                    continue
                if w not in col:
                    col[w] = 1 - col[u]
                    dq.append(w)
                elif col[w] == col[u]:
                    return False
    return True


def run(k, tries, batch, target):
    t0 = time.time()
    rng = random.Random(1)
    adjH, idx, closure, place, paths, sites, S, Dl, _ = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    ix = {p: i for i, p in enumerate(sites)}
    hadj = ep.host_adj(sites, S, Dl)
    n = len(sites)
    E = sorted(paths)
    P = {e: [ix[p] for p in paths[e]] for e in E}
    nbrs = [[v for v in range(n) if hadj[u] >> v & 1] for u in range(n)]
    nedges = sum(map(len, nbrs)) // 2
    assert len(place) == k * k and len(closure) == k
    # structure (hypotheses of MOBTERM_TAU section 4)
    assert all((len(p) - 1) % 2 == 1 for p in P.values())
    pe = {frozenset(uv) for p in P.values() for uv in zip(p, p[1:])}
    assert pe == {frozenset((u, v)) for u in range(n) for v in nbrs[u]}
    assert all(len(nbrs[v]) == 2 for p in P.values() for v in p[1:-1])
    assert not any(hadj[u] & hadj[v] for u in range(n) for v in nbrs[u])
    site_of = {v: ix[place[v]] for v in place}
    hv = {g: v for v, g in site_of.items()}
    owner = {g: e for e in E for g in P[e][1:-1]}
    assert len(hv) + len(owner) == n and not set(hv) & set(owner)
    print(f"k={k}: G[X] = embed_mobius({k},{k},9,5,5,30,5): {n} vertices, {nedges} edges, {len(E)} routed paths "
          f"({k} closure), path lengths {sorted({len(p) - 1 for p in P.values()})}; odd paths, degree-2 interiors, "
          "E = union of path edges, triangle-free")
    # upper bound hypotheses
    C = sorted(closure)
    for c in C:
        Sdel = {P[e][1] for e in C if e != c}
        rest = set(range(n)) - Sdel
        assert not bipartite(rest, nbrs)
        for v in P[c][1:-1]:
            assert bipartite(rest - {v}, nbrs)
    print(f"  upper bound: for each of the {k} closure paths c, S = first interior vertices of the other {k - 1} "
          f"closure paths: G-S not bipartite, G-S-v bipartite for every interior v of c => tau_nhp <= {k - 1}")
    # lower bound: cutting planes
    W, Wh, hit = [], [], []
    tau = 0
    while tau < target:
        dv = set(hit)
        adj = {v: {u for u in adjH[v] if u not in dv} for v in adjH if v not in dv}
        for _ in range(batch):
            r = find_k4(adj, tries, rng)
            assert r is not None, f"no odd K4 found avoiding H-vertices {hit}"
            Vh, Eh = r
            U = set()
            for e in E:
                if frozenset(e) in Eh:
                    U |= set(P[e])
            vs = tuple(sorted(U))
            typ, lens, cert = ep3.check_atom_full(sites, S, Dl, vs, hadj, holes_check=False)
            if cert is None:
                print(f"  odd K4 with path lengths {lens} not certified; skipped")
                continue
            assert cert[3] == cert[4] + 1
            assert {v for v in place if site_of[v] in U} == set(Vh) and not dv & set(Vh)
            W.append(frozenset(vs))
            Wh.append((sorted(Vh), sorted(E.index(e) for e in E if frozenset(e) in Eh)))
        # exact min hitting set over the k^2 H-sites (interior vertices are dominated, see docstring)
        nu, tau, tauf, pack, hit = ep.solve_pack_cover(k * k, [b for b, _ in Wh])
        print(f"k={k}: {len(W)} witnesses, min hitting set {tau}, {time.time() - t0:.0f}s", file=sys.stderr)
    print(f"  lower bound: {len(W)} certified non-h-perfect odd-K4 witnesses (w.x = alpha_w + 1 each); "
          f"MILP min hitting set over H-sites = {tau}, LP tau_f = {tauf:.4f}, nu = {nu}")
    # exact re-proof without MILP
    masks = {v: sum(1 << i for i, w in enumerate(W) if site_of[v] in w) for v in place}
    for g, e in owner.items():
        mg = sum(1 << i for i, w in enumerate(W) if g in w)
        assert mg & ~masks[e[0]] == 0 and mg & ~masks[e[1]] == 0
    full = (1 << len(W)) - 1
    cnt = 0
    for T in combinations(sorted(place), tau - 1):
        m = 0
        for v in T:
            m |= masks[v]
        assert m != full
        cnt += 1
    print(f"  exact: all {cnt} sets of {tau - 1} H-sites miss a witness (and interior vertices are dominated by "
          f"their path ends) => tau_nhp >= {tau}")
    res = f"= {k - 1}" if tau == k - 1 else f"in [{tau}, {k - 1}]"
    print(f"  tau_nhp(G[X]) {res} at k={k}; witnesses (H-vertices used; indices of H-edges in sorted(paths)):")
    for i, (b, es) in enumerate(Wh):
        print(f"    W{i}: H-vertices {b} edges {es}")
    print(f"k={k} done {time.time() - t0:.1f}s", file=sys.stderr)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, nargs="+", default=[3, 5])
    ap.add_argument("--tries", type=int, default=3000)
    ap.add_argument("--batch", type=int, default=1)
    ap.add_argument("--target", type=int, default=None, help="stop at this lower bound (default k-1)")
    a = ap.parse_args()
    for k in a.k:
        if k < 3 or k % 2 == 0:
            ap.error("k must be odd and >= 3")
        if a.target is not None and not 1 <= a.target <= k - 1:
            ap.error("--target must lie in 1..k-1")
        run(k, a.tries, a.batch, k - 1 if a.target is None else a.target)


if __name__ == "__main__":
    main()
