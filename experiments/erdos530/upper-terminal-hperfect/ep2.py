"""EP2 (Erdos #530, BOUND P9, task t-a227601d8f): two-pair hosts with nu = 1 and tau -> infinity for odd-K4 atoms
at bounded degree (Delta = 4), so P8's tau <= 2B nu cannot be replaced by any f(nu, Delta).

Construction.  H = Moebius grid M(k, L) (k, L odd): grid rows 0..k-1, columns 0..L-1, plus closure edges
(r, L-1)-(k-1-r, 0).  Every edge of H is replaced by a path of ODD length, and the subdivision is realised as an
INDUCED subgraph G[X] of the two-pair host with sums S = {0, delta} and lengths {1, D} (sites p = +f / -f, f large):
`route` places the branch vertices on a coarse lattice and routes each edge by BFS over (site, parity), keeping
every interior site non-adjacent to everything placed before.  `check_embedding` then recomputes G[X] from the
sites alone and asserts that its edge set is exactly the union of the routed paths.

Atoms.  `family` builds explicit odd-K4 subdivision subgraphs of H (a row-pair loop A = rows {a, k-1-a}, four
points on A, two disjoint chords of prescribed parity outside A), verified by `verify_k4`.  Each is mapped to the
vertex set of its subdivision in G[X] and re-checked by P8's ep.check_atom from the sites (imported, not copied).
tau over this family (exact MILP, hitting set logged and re-verified) is a LOWER bound for tau over all atoms of
G[X]; nu <= 1 for all atoms is the [paper proof] in EP2.md section 2 (the script checks its parity hypothesis:
every cycle of G[X] has length = number of closure paths used, mod 2, via a signed 2-colouring).

Treewidth.  Upper bound: the fold order of ep.py (sort by |2p - s1|, ties by p) is a linear layout; its bandwidth
b (computed, every edge checked) gives tw <= pw <= b.  Lower bound: G[X] contains a subdivision of the k x L
grid (verified as a subgraph), so tw >= min(k, L) = k  ([paper proof]: tw of the k x k grid is k; subdivision and
subgraphs don't increase tw).

Stdlib + scipy (via ep.solve_pack_cover); deterministic; timings to stderr; refuses to run without assertions.
"""
from collections import deque
from itertools import combinations
from pathlib import Path
import random
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import ep                                          # noqa: E402  (P8; check_atom, solve_pack_cover, host_adj)


# ----------------------------------------------------------------------------- H = Moebius grid
def mobius(k, L):
    assert k % 2 == 1 and L % 2 == 1
    idx = lambda r, c: r * L + c                   # noqa: E731
    adj = {v: set() for v in range(k * L)}
    closure = set()

    def add(u, v):
        adj[u].add(v)
        adj[v].add(u)
    for r in range(k):
        for c in range(L):
            if c + 1 < L:
                add(idx(r, c), idx(r, c + 1))
            if r + 1 < k:
                add(idx(r, c), idx(r + 1, c))
        add(idx(r, L - 1), idx(k - 1 - r, 0))
        closure.add(tuple(sorted((idx(r, L - 1), idx(k - 1 - r, 0)))))
    return adj, idx, closure


# ----------------------------------------------------------------------------- explicit odd-K4 family in H
def parity_path(adj, s, t, par, avoid):
    """Shortest s-t walk of length = par (mod 2) with interior outside `avoid`; None unless it is a path."""
    prev = {(s, 0): None}
    dq = deque([(s, 0)])
    while dq and (t, par) not in prev:
        u, q = dq.popleft()
        for w in sorted(adj[u]):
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


def verify_k4(adj, paths):
    """Six paths between four branch vertices: internally disjoint, edges of H, all four faces odd.
    Returns (vertex set, edge set) or None."""
    br = set()
    for P in paths.values():
        br |= {P[0], P[-1]}
    assert len(br) == 4 and len(paths) == 6
    inner = [set(P[1:-1]) for P in paths.values()]
    allin = set().union(*inner)
    assert sum(map(len, inner)) == len(allin) and not allin & br
    for P in paths.values():
        assert all(v in adj[u] for u, v in zip(P, P[1:]))
    ln = {frozenset((P[0], P[-1])): len(P) - 1 for P in paths.values()}
    assert len(ln) == 6
    for x, y, z in combinations(sorted(br), 3):
        if (ln[frozenset((x, y))] + ln[frozenset((y, z))] + ln[frozenset((x, z))]) % 2 == 0:
            return None
    return frozenset(br | allin), frozenset(frozenset(e) for P in paths.values() for e in zip(P, P[1:]))


def family(k, L):
    adj, idx, _ = mobius(k, L)
    fam = set()
    for a in range(k // 2):
        a2 = k - 1 - a
        cyc = [idx(a, c) for c in range(L)] + [idx(a2, c) for c in range(L)]
        pos = {v: i for i, v in enumerate(cyc)}
        A = set(cyc)
        for c1, c2 in combinations(range(L), 2):
            for c3, c4 in combinations(range(L), 2):
                w = [idx(a, c1), idx(a, c2), idx(a2, c3), idx(a2, c4)]
                arcs = {}
                for i in range(4):
                    x, y = w[i], w[(i + 1) % 4]
                    P, j = [], pos[x]
                    while True:
                        P.append(cyc[j])
                        if cyc[j] == y:
                            break
                        j = (j + 1) % len(cyc)
                    arcs[(i, (i + 1) % 4)] = P
                e = lambda i, j: len(arcs[(i, j)]) - 1          # noqa: E731
                p13 = (e(0, 1) + e(1, 2) + 1) % 2
                p24 = (e(1, 2) + e(2, 3) + 1) % 2
                for order in (0, 1):
                    if order == 0:
                        X = parity_path(adj, w[0], w[2], p13, A)
                        Y = X and parity_path(adj, w[1], w[3], p24, A | set(X))
                    else:
                        Y = parity_path(adj, w[1], w[3], p24, A)
                        X = Y and parity_path(adj, w[0], w[2], p13, A | set(Y))
                    if not X or not Y:
                        continue
                    paths = dict(arcs)
                    paths[(0, 2)] = X
                    paths[(1, 3)] = Y
                    r = verify_k4(adj, paths)
                    if r:
                        fam.add(r)
    return sorted(fam, key=lambda r: (sorted(r[0]), sorted(map(sorted, r[1]))))


# ----------------------------------------------------------------------------- embedding into a two-pair host
def host_nbrs(p, S, Dl):
    out = {s - p for s in S} | {p + d for d in Dl} | {p - d for d in Dl}
    out.discard(p)
    return out


def route(H_edges, place, S, Dl, inside, want_par):
    used = set(place.values())
    paths = {}
    for e in H_edges:
        A, Bv = place[e[0]], place[e[1]]

        def ok(v):
            return v not in used and inside(v) and (host_nbrs(v, S, Dl) & used) <= {A, Bv}
        start, goal = (A, 0), (Bv, want_par[e])
        prev = {start: None}
        dq = deque([start])
        while dq and goal not in prev:
            u, q = dq.popleft()
            for w in sorted(host_nbrs(u, S, Dl)):
                st = (w, 1 - q)
                if st in prev:
                    continue
                if w == Bv:
                    if u != A:
                        prev[st] = (u, q)
                    continue
                if ok(w) and (u == A or A not in host_nbrs(w, S, Dl)):
                    prev[st] = (u, q)
                    dq.append(st)
        if goal not in prev:
            return None
        P = [goal]
        while prev[P[-1]] is not None:
            P.append(prev[P[-1]])
        P = [v for v, _ in reversed(P)]
        if len(set(P)) != len(P):
            return None
        if any(P[j] in host_nbrs(P[i], S, Dl) for i in range(len(P)) for j in range(i + 2, len(P))):
            return None
        paths[e] = P
        used |= set(P)
    return paths


def check_embedding(paths, place, S, Dl):
    """Recompute G[X] from the sites: its edges must be exactly the routed path edges."""
    X = set().union(*map(set, paths.values()))
    want = {frozenset(e) for P in paths.values() for e in zip(P, P[1:])}
    got = {frozenset((u, v)) for u, v in combinations(sorted(X), 2) if (u + v) in S or abs(u - v) in Dl}
    inner = [set(P[1:-1]) for P in paths.values()]
    allin = set().union(*inner)
    assert sum(map(len, inner)) == len(allin) and not allin & set(place.values())
    assert got == want
    return sorted(X)


def embed_mobius(k, L, sp, delta, mg, tries, seed):
    adj, idx, closure = mobius(k, L)
    E = sorted({tuple(sorted((u, v))) for u in adj for v in adj[u]})
    D = sp * (L + 2 * mg) + 2
    S, Dl = {0, delta}, {1, D}
    F0, rows = 3 * D, sp * (k + 2 * mg + 2)

    def inside(p):
        f = abs(p)
        return F0 <= f < F0 + rows * D and 1 <= (f - F0) % D <= D - 2
    place = {idx(r, c): F0 + sp * (c + mg) + D * sp * (r + mg + 1) for r in range(k) for c in range(L)}
    rng = random.Random(seed)
    for t in range(tries):
        E2 = sorted(E, key=lambda e: (e in closure, rng.random()))
        paths = route(E2, place, S, Dl, inside, {e: 1 for e in E2})
        if paths:
            break
    assert paths, "routing failed"
    sites = check_embedding(paths, place, S, Dl)
    return adj, idx, closure, place, paths, sites, sorted(S), sorted(Dl), t


# ----------------------------------------------------------------------------- certificates
def signed_colouring(sites, S, Dl, paths, closure):
    """Parity hypothesis of the nu <= 1 proof: colour X so that edges on closure paths' FIRST edge join equal
    colours and every other edge joins different colours.  Then |C| = #closure paths on C (mod 2) for every cycle C."""
    flip = {frozenset(paths[e][:2]) for e in closure}
    nb = {p: [q for q in host_nbrs(p, set(S), set(Dl)) if q in set(sites)] for p in sites}
    col = {}
    for s0 in sites:
        if s0 in col:
            continue
        col[s0] = 0
        dq = deque([s0])
        while dq:
            u = dq.popleft()
            for v in nb[u]:
                c = col[u] ^ (0 if frozenset((u, v)) in flip else 1)
                if v in col:
                    assert col[v] == c, "parity hypothesis fails"
                else:
                    col[v] = c
                    dq.append(v)
    return True


def fold_bandwidth(sites, S, adj):
    s1 = min(S)
    order = sorted(range(len(sites)), key=lambda v: (abs(2 * sites[v] - s1), sites[v]))
    pos = {v: i for i, v in enumerate(order)}
    return max(abs(pos[u] - pos[v]) for u in range(len(sites)) for v in range(len(sites)) if adj[u] >> v & 1)


def grid_subgraph_ok(k, L, idx, place, paths):
    """The k x L grid (closure edges removed) is subdivided inside G[X]: its edges are routed paths."""
    for r in range(k):
        for c in range(L):
            for e in ((idx(r, c), idx(r, c + 1)) if c + 1 < L else None,
                      (idx(r, c), idx(r + 1, c)) if r + 1 < k else None):
                if e:
                    assert e in paths and paths[e][0] == place[e[0]] and paths[e][-1] == place[e[1]]
    return True


def main():
    out = []

    def log(s=""):
        print(s, flush=True)
        out.append(s)
    log("# EP2 (t-a227601d8f): Moebius-grid hosts, odd-K4 atoms, nu = 1 and tau >= (k-1)/2 at Delta = 4")
    log("tau values below are [exact computation] over the explicit verified family (a lower bound for tau over")
    log("all atoms); nu <= 1 over ALL atoms is the [paper proof] of EP2.md section 2.")
    log()
    log("## Part 1: the family in H = M(k, L) itself")
    for k in (3, 5, 7, 9, 11, 13):
        fam = family(k, k)
        nu, tau, tauf, pack, hit = ep.solve_pack_cover(k * k, [tuple(sorted(V)) for V, _ in fam])
        assert tau == (k - 1) // 2
        log(f"M({k},{k}): {len(fam)} verified odd-K4 subgraphs, sizes {min(len(V) for V, _ in fam)}.."
            f"{max(len(V) for V, _ in fam)}; tau_family={tau} tau_f={tauf:.4f} nu_family={nu}; "
            f"hitting set (r,c): {[divmod(v, k) for v in hit]}")
    log()
    log("## Part 2: induced odd subdivisions of M(k,k) in two-pair hosts S={0,delta}, lengths {1,D}")
    for k, sp, delta, mg in ((3, 9, 5, 5), (5, 9, 5, 5), (7, 9, 5, 5), (9, 9, 5, 5)):
        t0 = time.time()
        adj, idx, closure, place, paths, sites, S, Dl, tries = embed_mobius(k, k, sp, delta, mg, 30, 5)
        ix = {p: i for i, p in enumerate(sites)}
        hadj = ep.host_adj(sites, S, Dl)
        Delta = max(map(ep.popcount, hadj))
        assert signed_colouring(sites, S, Dl, paths, closure)
        assert grid_subgraph_ok(k, k, idx, place, paths)
        assert all(len(P) % 2 == 0 for P in paths.values())          # odd number of edges
        host_fam = set()
        for V, Ed in family(k, k):
            U = {place[v] for v in V}
            for e in Ed:
                u, v = sorted(e)
                U |= set(paths[(u, v)])
            vs = sorted(ix[p] for p in U)
            odd, trif, _ = ep.check_atom(sites, S, Dl, vs)
            assert odd and trif
            host_fam.add(tuple(vs))
        host_fam = sorted(host_fam)
        nu, tau, tauf, pack, hit = ep.solve_pack_cover(len(sites), host_fam)
        s1, B = ep.fold_params(S, Dl)
        bw = fold_bandwidth(sites, S, hadj)
        log(f"k=L={k}: sums S={S} lengths D={Dl}  n={len(sites)} Delta={Delta} B={B}  routing tries={tries + 1}")
        log(f"    family: {len(host_fam)} atoms, all re-checked by ep.check_atom (odd faces, triangle-free), "
            f"sizes {min(map(len, host_fam))}..{max(map(len, host_fam))}")
        log(f"    tau >= tau_family = {tau}  (tau_f = {tauf:.4f}),  nu = 1 (family packing {nu}; <= 1 by the paper proof)")
        log(f"    hitting set of the family (sites): {sorted(sites[v] for v in hit)}")
        log(f"    one atom (sites): {ep.fmt_set(sites, pack[0])}")
        log(f"    treewidth: {k} <= tw <= pw <= fold bandwidth {bw}")
        print(f"k={k}: {time.time() - t0:.1f} s", file=sys.stderr)
    log()
    log("Every row: G[X] equals the routed odd subdivision of M(k,k) (recomputed from the sites); signed colouring holds.")
    return out


if __name__ == "__main__":
    t0 = time.time()
    main()
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
