"""EP3 (Erdos #530, BOUND P9b, task t-b343b50bea): are EP2's odd-K4 atoms non-h-perfect?  tau for the
certified non-h-perfect members of EP2's family in the Moebius-grid two-pair hosts.

For every member U of EP2's family (rebuilt with ep2.embed_mobius / ep2.family exactly as ep2.main does), G[U] is a
triangle-free subdivision of K4 with four odd faces (re-checked by ep.check_atom).  For triangle-free graphs the
clique rows of H(G) are the edge rows, and the induced odd cycles of a K4 subdivision are among its 7 cycles (4 faces,
3 quads; the quads are even when all faces are odd).  So H(G[U]) = {x >= 0, x_u + x_v <= 1 on edges,
x(F) <= (|F|-1)/2 on the four faces F}.

Certificate (`certify`).  Pick a set Z of "heavy" vertices, stable in G[U], with |Z cap F| = (|F|-3)/2 on every face,
and put x = 1/3 on U - Z and 2/3 on Z.  Then every edge row holds (Z is stable), every face row holds with equality
(x(F) = |F|/3 + |Z cap F|/3 = (|F|-1)/2), and x is fractional.  Z is found by trying the stable subsets B of the four
branch vertices and filling each path interior greedily with as many heavies as fit.  w = the sum of the rows tight at
x (integer vector); alpha_w is computed EXACTLY by cover.alpha_dp (16 branch states + a DP along each path); the
certificate is w.x > alpha_w.  So x lies in H(G[U]) but not in STAB(G[U]): G[U] is not h-perfect.  For |U| <= 22
census.check_point re-checks the point independently (all cliques, all induced odd holes, brute-force alpha_w);
for k <= 5 census.holes re-checks that the only induced odd holes of G[U] are its four faces.

tau_nhp = exact min hitting set (ep.solve_pack_cover, MILP, re-verified with integers) of the certified members.

Stdlib + scipy (via ep); deterministic; timings to stderr only; refuses to run without assertions.
"""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
import ep                                          # noqa: E402  (P8: check_atom, host_adj, solve_pack_cover)
import ep2                                         # noqa: E402  (P9: embed_mobius, family)
import cover                                       # noqa: E402  (COVER: alpha_dp)
import realize                                     # noqa: E402  (imports census from terminal-census)
import census                                      # noqa: E402  (terminal-census: check_point, holes)
assert Path(census.__file__).resolve().parent.name == "terminal-census"

TRIPLES = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))
CHECK_POINT_MAX = 22


# ----------------------------------------------------------------------------- structure of one atom
def k4_structure(nb):
    """nb: v -> set of neighbours inside U.  Returns (branch list, {(i, j): path b_i..b_j}) or fails."""
    deg = {v: len(nb[v]) for v in nb}
    br = sorted(v for v in nb if deg[v] == 3)
    assert len(br) == 4 and all(d in (2, 3) for d in deg.values())
    pos = {b: i for i, b in enumerate(br)}
    P = {}
    for a in br:
        for t in sorted(nb[a]):
            path, prev, cur = [a], a, t
            while deg[cur] == 2:
                path.append(cur)
                prev, cur = cur, next(u for u in nb[cur] if u != prev)
            path.append(cur)
            i, j = pos[a], pos[cur]
            assert i != j
            key = (min(i, j), max(i, j))
            P[key] = path if i < j else path[::-1]
    assert len(P) == 6
    inner = [v for p in P.values() for v in p[1:-1]]
    assert len(inner) == len(set(inner)) and len(inner) + 4 == len(nb)
    return br, P


def relabel(br, P):
    """Branch vertices -> 0..3, interiors after them; returns adj bitmasks, paths (relabelled), old->new map."""
    lab = {b: i for i, b in enumerate(br)}
    for key in sorted(P):
        for v in P[key][1:-1]:
            lab[v] = len(lab)
    n = len(lab)
    adj = [0] * n
    Q = {}
    for key, p in P.items():
        q = [lab[v] for v in p]
        Q[key] = q
        for u, v in zip(q, q[1:]):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj, Q, lab


def faces(Q):
    out = []
    for i, j, k in TRIPLES:
        C = Q[(i, j)][:-1] + Q[(j, k)][:-1] + Q[(i, k)][::-1][:-1]
        assert len(set(C)) == len(C)
        out.append(C)
    return out


def quads(Q):
    def seg(u, v):
        return Q[(u, v)] if u < v else Q[(v, u)][::-1]
    out = []
    for cyc in ((0, 1, 3, 2), (0, 1, 2, 3), (0, 2, 1, 3)):
        C = []
        for u, v in zip(cyc, cyc[1:] + cyc[:1]):
            C += seg(u, v)[:-1]
        assert len(set(C)) == len(C)
        out.append(C)
    return out


def parity_type(Q):
    ev = sorted(key for key, p in Q.items() if (len(p) - 1) % 2 == 0)
    if not ev:
        return "all-odd"
    if len(ev) == 3:
        return "star"
    assert len(ev) == 4
    return "C4"


# ----------------------------------------------------------------------------- the certificate
def heavy_set(adj, Q, B):
    Z = set(B)
    for key in sorted(Q):
        p = Q[key]
        inner = p[1:-1]
        lo = 1 if p[0] in Z else 0
        hi = len(inner) - (1 if p[-1] in Z else 0)
        Z |= set(inner[lo:hi:2])
    return Z


def certify(adj, Q):
    """Return (B, x, w, w.x, alpha_w) or None."""
    n = len(adj)
    F = faces(Q)
    assert all(len(C) % 2 == 1 and len(C) >= 5 for C in F)
    assert all(len(C) % 2 == 0 for C in quads(Q))
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if adj[u] >> v & 1]
    for r in range(5):
        for B in combinations(range(4), r):
            if any(adj[u] >> v & 1 for u, v in combinations(B, 2)):
                continue
            Z = heavy_set(adj, Q, B)
            if any(u in Z and v in Z for u, v in edges):
                continue
            if any(2 * len(Z & set(C)) != len(C) - 3 for C in F):
                continue
            x = [Fraction(2, 3) if v in Z else Fraction(1, 3) for v in range(n)]
            assert all(x[u] + x[v] <= 1 for u, v in edges)
            assert all(2 * sum(x[v] for v in C) == len(C) - 1 for C in F)       # all four faces tight
            w = [0] * n
            for u, v in edges:
                if x[u] + x[v] == 1:
                    w[u] += 1
                    w[v] += 1
            for C in F:
                for v in C:
                    w[v] += 1
            val = sum(wi * xi for wi, xi in zip(w, x))
            al = cover.alpha_dp(adj, [Q[key] for key in sorted(Q)], w)
            if val > al:
                return B, x, w, val, al
    return None


def check_atom_full(sites, S, Dl, vs, hadj, holes_check):
    odd, trif, _ = ep.check_atom(sites, S, Dl, vs)
    assert odd and trif
    U = set(vs)
    nb = {v: {u for u in U if hadj[v] >> u & 1} for v in U}
    br, P = k4_structure(nb)
    adj, Q, lab = relabel(br, P)
    if holes_check:                                # the only induced odd holes are the four faces
        nbl = {v: {u for u in range(len(adj)) if adj[v] >> u & 1} for v in range(len(adj))}
        odd_holes = {H for H in census.holes(range(len(adj)), nbl, len(adj)) if len(H) % 2}
        assert odd_holes == {frozenset(C) for C in faces(Q)}
    cert = certify(adj, Q)
    if cert and len(adj) <= CHECK_POINT_MAX:
        nbl = {v: {u for u in range(len(adj)) if adj[v] >> u & 1} for v in range(len(adj))}
        assert census.check_point(range(len(adj)), nbl, dict(enumerate(cert[1])), dict(enumerate(cert[2]))) \
            == (cert[3], cert[4])
    lens = tuple(len(Q[key]) - 1 for key in sorted(Q))
    return parity_type(Q), lens, cert


# ----------------------------------------------------------------------------- small abstract K4 subdivisions
def abstract(lens):
    """K4 subdivision with path lengths lens over sorted pairs (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)."""
    n, P = 4, {}
    for key, ln in zip(sorted(combinations(range(4), 2)), lens):
        P[key] = [key[0]] + list(range(n, n + ln - 1)) + [key[1]]
        n += ln - 1
    adj = [0] * n
    for p in P.values():
        for u, v in zip(p, p[1:]):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj, P


def column_family(k, L):
    """Paper family of EP3.md section 3: row-pair loop A_a (rows a, k-1-a) plus the two column segments
    (a, c) .. (k-1-a, c) for columns c1 < c2.  Returns (vertex set, edge set) in H, checked by ep2.verify_k4."""
    adj, idx, _ = ep2.mobius(k, L)
    out = []
    for a in range(k // 2):
        a2 = k - 1 - a
        cyc = [idx(a, c) for c in range(L)] + [idx(a2, c) for c in range(L)]
        pos = {v: i for i, v in enumerate(cyc)}
        for c1, c2 in combinations(range(L), 2):
            w = [idx(a, c1), idx(a, c2), idx(a2, c1), idx(a2, c2)]
            paths = {}
            for i in range(4):
                x, y = w[i], w[(i + 1) % 4]
                P, j = [], pos[x]
                while True:
                    P.append(cyc[j])
                    if cyc[j] == y:
                        break
                    j = (j + 1) % len(cyc)
                paths[(i, (i + 1) % 4)] = P
            paths[(0, 2)] = [idx(r, c1) for r in range(a, a2 + 1)]
            paths[(1, 3)] = [idx(r, c2) for r in range(a, a2 + 1)]
            r = ep2.verify_k4(adj, paths)
            assert r, "column member must have four odd faces"
            out.append(r)
    return out


def main():
    out = []

    def log(s=""):
        print(s, flush=True)
        out.append(s)
    log("# EP3 (t-b343b50bea): are EP2's odd-K4 atoms non-h-perfect?  tau_nhp vs tau_family in EP2's hosts")
    log("Certificate per member: stable heavy set Z, x = 1/3 + [v in Z]/3, w = sum of tight rows (integers),")
    log("w.x > alpha_w with alpha_w exact (cover.alpha_dp).  All four faces are tight at x.")
    log()
    log("## Part 0: controls on small abstract K4 subdivisions (lengths of 01,02,03,12,13,23)")
    for lens, expect in (((1, 1, 3, 3, 1, 1), True),      # F(3,3) = M16, COVER
                         ((2, 2, 1, 1, 2, 2), False),     # G?LTMO: matching 03,12 direct, 4-cycle subdivided once
                         ((2, 2, 3, 3, 2, 2), True),      # C4 type with long matching paths
                         ((2, 2, 2, 3, 3, 3), True),      # star type
                         ((3, 3, 3, 3, 3, 3), True)):     # all-odd, every path long
        adj, P = abstract(lens)
        cert = certify(adj, P)
        n = len(adj)
        clip_frac = None
        if n <= 13:                                   # exact vertex enumeration of H(G)
            pts = realize.clip(n, realize.relaxation_rows(adj))
            clip_frac = sum(1 for p in pts if p[-1] > 1)
            assert (clip_frac > 0) == expect
        assert (cert is not None) == expect
        log(f"lens {lens}: n={n} type={parity_type(P)} certificate={'yes' if cert else 'none'}"
            + (f" (w.x={cert[3]} > alpha_w={cert[4]})" if cert else "")
            + (f"; realize.clip: {clip_frac} fractional vertices of H(G)" if clip_frac is not None else ""))
    log("G?LTMO is h-perfect (clip: H(G) integral), so the certificate search correctly finds nothing there.")
    log()
    log("## Part 1: EP2's host families")
    summary = []
    for k, sp, delta, mg in ((3, 9, 5, 5), (5, 9, 5, 5), (7, 9, 5, 5), (9, 9, 5, 5)):
        t0 = time.time()
        adjH, idx, closure, place, paths, sites, S, Dl, tries = ep2.embed_mobius(k, k, sp, delta, mg, 30, 5)
        ix = {p: i for i, p in enumerate(sites)}
        hadj = ep.host_adj(sites, S, Dl)
        host_fam = set()
        for V, Ed in ep2.family(k, k):                # exactly as ep2.main maps members into the host
            U = {place[v] for v in V}
            for e in Ed:
                u, v = sorted(e)
                U |= set(paths[(u, v)])
            host_fam.add(tuple(sorted(ix[p] for p in U)))
        host_fam = sorted(host_fam)
        col_fam = set()
        for V, Ed in column_family(k, k):
            U = {place[v] for v in V}
            for e in Ed:
                u, v = sorted(e)
                U |= set(paths[(u, v)])
            col_fam.add(tuple(sorted(ix[p] for p in U)))
        col_fam = sorted(col_fam)
        minlen = min(len(P) - 1 for P in paths.values())
        types, certified, failed, lens_seen = Counter(), [], [], Counter()
        for vs in host_fam:
            typ, lens, cert = check_atom_full(sites, S, Dl, vs, hadj, holes_check=(k <= 5))
            types[typ] += 1
            lens_seen[min(lens)] += 1
            if cert:
                certified.append(vs)
            else:
                failed.append((vs, typ, lens))
        nu_f, tau_f, tauf_f, _, hit_f = ep.solve_pack_cover(len(sites), host_fam)
        nu_n, tau_n, tauf_n, _, hit_n = ep.solve_pack_cover(len(sites), certified)
        assert set(hit_n) and all(set(hit_n) & set(a) for a in certified)
        log(f"k=L={k}: n={len(sites)} B={max(Dl)}; routed H-edge paths have odd length >= {minlen}; "
            f"members {len(host_fam)} (parity types {dict(sorted(types.items()))}; holes re-checked: {k <= 5})")
        log(f"    certified non-h-perfect: {len(certified)} of {len(host_fam)};  no certificate: {len(failed)}")
        for vs, typ, lens in failed[:10]:
            log(f"      uncertified: type {typ} path lengths {lens}")
        log(f"    tau_family = {tau_f} (tau_f {tauf_f:.4f}), tau_nhp = {tau_n} (tau_f {tauf_n:.4f}), nu_nhp = {nu_n}")
        log(f"    hitting set of the certified members (sites): {sorted(sites[v] for v in hit_n)}")
        col_cert = [vs for vs in col_fam if check_atom_full(sites, S, Dl, vs, hadj, holes_check=(k <= 5))[2]]
        assert len(col_cert) == len(col_fam)
        nu_c, tau_c, tauf_c, _, hit_c = ep.solve_pack_cover(len(sites), col_fam)
        assert tau_c >= (k - 1) // 2
        log(f"    column family (EP3.md section 3): {len(col_fam)} members, all certified non-h-perfect, "
            f"{len(set(col_fam) & set(host_fam))} of them also in EP2's family; tau_col = {tau_c} (tau_f {tauf_c:.4f}), "
            f"nu_col = {nu_c}; hitting set (sites): {sorted(sites[v] for v in hit_c)}")
        summary.append((k, len(host_fam), len(certified), tau_f, tau_n))
        print(f"k={k}: {time.time() - t0:.1f} s", file=sys.stderr)
    log()
    log("## Summary: k, members, certified non-h-perfect, tau_family, tau_nhp, (k-1)/2")
    for k, m, c, tf, tn in summary:
        assert tn >= (k - 1) // 2
        log(f"k={k}: {m} members, {c} certified, tau_family={tf}, tau_nhp={tn}, (k-1)/2={(k - 1) // 2}")
    return out


if __name__ == "__main__":
    t0 = time.time()
    main()
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
