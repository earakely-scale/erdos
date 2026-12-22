"""EP4 (Erdos #530, BOUND P9d, task t-6aa6d6c2b4): an EXPLICIT induced odd embedding of the Moebius grid M(k,k)
in a two-pair host (sums {0, delta}, lengths {1, D}) for every odd k -- the formulas of EP4.md section 1, no search.

Positive sites f = F0 + col + D*row with 1 <= col <= D-2 form exactly the grid graph on (row, col); a negative site
-x is adjacent to the positive sites x and x + delta only, so (+x, -x, +(x+delta)) is a "bridge" that skips delta = 5
columns of one row.  Branch vertex (r, c) of M(k,k) sits at cell (Y0 + s r, X0 + s c); grid edges are straight
segments of odd length s.  Closure path r runs east, north, west (bridging every left vertical it crosses), south,
east, plus one extra bridge when its length would otherwise be even.

For each listed odd k the script builds the placement from the formulas, then asserts:
  * the induced edge set recomputed from the sites equals the union of the routed paths (an O(n) check that uses
    the host adjacency rule directly; for k <= 9 also ep2.check_embedding itself, the O(n^2) pairwise check);
  * every routed path has odd length (>= s for grid edges), interiors disjoint and branch-free;
  * Delta(G[X]) = 4, ep2.signed_colouring (the parity hypothesis of EP2 section 2's nu <= 1 proof),
    ep2.grid_subgraph_ok;
  * D, n, path lengths and bridge counts equal the closed forms of EP4.md section 1.
Stdlib only (imports ep2.py, which imports ep.py); deterministic; timings to stderr; refuses to run without asserts.
"""
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import ep2                                         # noqa: E402  (mobius, host_nbrs, check_embedding, ...)

S_STEP, GAP, HSTEP, DELTA = 5, 2, 6, 5             # s (grid edge length), g, h, delta


def params(k, s=S_STEP, g=GAP, h=HSTEP):
    X0 = h * k + 3
    Y0 = g * k + 1
    D = X0 + s * (k - 1) + g * k + 2               # = (h+s+g) k + 5 - s
    return X0, Y0, D, 3 * D


def build(k, s=S_STEP, g=GAP, h=HSTEP, delta=DELTA):
    """Explicit placement.  Returns (adj, idx, closure, place, paths, S, Dl, info)."""
    assert k % 2 == 1 and k >= 3 and s % 2 == 1 and s >= 3 and g >= 2 and h >= 6 and delta == 5
    X0, Y0, D, F0 = params(k, s, g, h)
    site = lambda row, col: F0 + col + D * row     # noqa: E731
    adj, idx, closure = ep2.mobius(k, k)
    place = {idx(r, c): site(Y0 + s * r, X0 + s * c) for r in range(k) for c in range(k)}
    paths, info = {}, {}

    def key(u, v):
        return (u, v) if u < v else (v, u)

    def orient(u, v, P):
        return P if u < v else P[::-1]

    # grid edges: straight segments
    for r in range(k):
        for c in range(k):
            R, C = Y0 + s * r, X0 + s * c
            if c + 1 < k:
                paths[key(idx(r, c), idx(r, c + 1))] = orient(idx(r, c), idx(r, c + 1),
                                                              [site(R, C + t) for t in range(s + 1)])
            if r + 1 < k:
                paths[key(idx(r, c), idx(r + 1, c))] = orient(idx(r, c), idx(r + 1, c),
                                                              [site(R + t, C) for t in range(s + 1)])
    Xr = X0 + s * (k - 1)
    W = [X0 - h * (k - r) for r in range(k)]
    mid = X0 + (s * (k - 1)) // 2                   # extra-bridge column, above the grid
    for r in range(k):
        E, T = Xr + g * (r + 1), Y0 - g * (r + 1)
        R1, R2 = Y0 + s * r, Y0 + s * (k - 1 - r)
        bcols = [W[q] for q in range(r + 1, k)]     # crossings: left verticals of q > r
        manhattan = 4 * g * (r + 1) + 2 * s * (k - 1) + 2 * h * (k - r)
        extra = (manhattan - 3 * len(bcols)) % 2 == 0
        if extra:
            bcols.append(mid)
        P = [site(R1, Xr + t) for t in range(E - Xr + 1)]               # east
        P += [site(R1 - t, E) for t in range(1, R1 - T + 1)]            # north
        col = E                                                         # west along row T, with bridges
        for bc in sorted(bcols, reverse=True):
            while col > bc + 3:
                col -= 1
                P.append(site(T, col))
            x = site(T, bc - 2)                                         # P[-1] = x + delta
            assert P[-1] == x + delta
            P += [-x, x]
            col = bc - 2
        while col > W[r]:
            col -= 1
            P.append(site(T, col))
        P += [site(T + t, W[r]) for t in range(1, R2 - T + 1)]          # south
        P += [site(R2, W[r] + t) for t in range(1, X0 - W[r] + 1)]      # east into (k-1-r, 0)
        u, v = idx(r, k - 1), idx(k - 1 - r, 0)
        assert P[0] == place[u] and P[-1] == place[v]
        assert key(u, v) in closure
        paths[key(u, v)] = orient(u, v, P)
        ell = len(P) - 1
        assert ell == manhattan - 3 * len(bcols) and ell % 2 == 1
        assert extra == (r % 2 == 0)                                    # closed form: extra bridge iff r even
        info[r] = (ell, len(bcols) - extra, extra)
    S, Dl = {0, delta}, {1, D}
    return adj, idx, closure, place, paths, S, Dl, info, (X0, Y0, D, F0)


def fast_check(paths, place, S, Dl):
    """Same assertions as ep2.check_embedding, in O(n): every G[X] edge is found from host_nbrs."""
    X = set().union(*map(set, paths.values()))
    want = {frozenset(e) for P in paths.values() for e in zip(P, P[1:])}
    got = set()
    for u in X:
        for v in ep2.host_nbrs(u, S, Dl):
            if v in X:
                got.add(frozenset((u, v)))
    inner = [set(P[1:-1]) for P in paths.values()]
    allin = set().union(*inner)
    assert sum(map(len, inner)) == len(allin) and not allin & set(place.values())
    assert got == want
    deg = {}
    for e in got:
        for u in e:
            deg[u] = deg.get(u, 0) + 1
    return sorted(X), max(deg.values())


def closed_n(k, s=S_STEP, g=GAP, h=HSTEP):
    """n from EP4.md section 1: branch + grid interiors + closure interiors."""
    tot = k * k + 2 * k * (k - 1) * (s - 1)
    for r in range(k):
        ell = 4 * g * (r + 1) + 2 * s * (k - 1) + 2 * h * (k - r) - 3 * (k - 1 - r) - 3 * (r % 2 == 0)
        tot += ell - 1
    return tot


def control(k):
    """Negative control: undo ONE crossing bridge (walk straight through the left vertical instead); both checkers
    must reject the result.  Shows the induced-edge check is not vacuous."""
    adj, idx, closure, place, paths, S, Dl, info, (X0, Y0, D, F0) = build(k)
    e = tuple(sorted((idx(1, k - 1), idx(k - 2, 0))))   # closure path r = 1: odd r, so no extra bridge
    assert info[1][2] == 0 and info[1][1] >= 1
    P = paths[e]
    j = next(i for i, x in enumerate(P) if x < 0)
    a, b = P[j - 1], P[j + 1]
    step = 1 if b > a else -1
    paths[e] = P[:j] + list(range(a + step, b, step)) + P[j + 1:]
    res = []
    for chk in (fast_check, ep2.check_embedding):
        try:
            chk(paths, place, S, Dl)
            res.append("ACCEPTED")
        except AssertionError:
            res.append("rejected")
    assert res == ["rejected", "rejected"]
    return res


def main(ks):
    out = []

    def log(x=""):
        print(x, flush=True)
        out.append(x)
    log("# EP4 (t-6aa6d6c2b4): explicit induced odd subdivisions of M(k,k) in two-pair hosts, all formulas")
    log(f"# s={S_STEP} g={GAP} h={HSTEP} delta={DELTA}; X0=h k+3, Y0=g k+1, D=(h+s+g)k+5-s={HSTEP + S_STEP + GAP}k"
        f"{5 - S_STEP:+d}, F0=3D; n=(55k^2-18k-3)/2")
    log("k  n      D=B   bridges(crossing+extra)  closure lengths min..max  Delta  checks")
    for k in ks:
        t0 = time.time()
        adj, idx, closure, place, paths, S, Dl, info, (X0, Y0, D, F0) = build(k)
        assert D == (HSTEP + S_STEP + GAP) * k + 5 - S_STEP
        sites, Delta = fast_check(paths, place, S, Dl)
        assert Delta == 4
        assert all(len(P) % 2 == 0 for P in paths.values())            # odd number of edges
        assert all(len(P) - 1 == S_STEP for e, P in paths.items() if e not in closure)
        assert len(paths) == 2 * k * (k - 1) + k
        assert len(sites) == closed_n(k) == (55 * k * k - 18 * k - 3) // 2
        assert ep2.signed_colouring(sites, sorted(S), sorted(Dl), paths, closure)
        assert ep2.grid_subgraph_ok(k, k, idx, place, paths)
        assert sum(b for _, b, _ in info.values()) == k * (k - 1) // 2
        chk = "fast"
        if k <= 9:
            assert ep2.check_embedding(paths, place, S, Dl) == sites
            chk = "fast+ep2.check_embedding"
        lens = [info[r][0] for r in range(k)]
        log(f"{k:<2} {len(sites):<6} {D:<5} {sum(b for _, b, _ in info.values())}+"
            f"{sum(e for _, _, e in info.values()):<21} {min(lens)}..{max(lens):<20} {Delta}      {chk}")
        print(f"k={k}: {time.time() - t0:.1f} s", file=sys.stderr)
    log()
    for k in (5, 7):
        log(f"control k={k}: one crossing bridge replaced by the straight row -> fast_check / ep2.check_embedding: "
            f"{' / '.join(control(k))}")
    log()
    log("Every row: G[X] equals the routed odd subdivision of M(k,k) (recomputed from the sites), Delta(G[X]) = 4,")
    log("signed colouring holds, the k x k grid is subdivided; n, D, lengths and bridge counts match the closed forms.")
    return out


if __name__ == "__main__":
    t0 = time.time()
    ks = [int(a) for a in sys.argv[1:]] or list(range(3, 26, 2))
    main(ks)
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
