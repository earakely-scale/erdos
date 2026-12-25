"""SIGFOLD8 (Erdos #530, BOUND P8p, t-bcb2ab2a34): hub-free atoms of the blown-up odd wheels B_{t,r}.

R_{t,r} = B_{t,r} - hub: the blow-up of C_{2r+1} with independent parts of size t (P_i complete to
P_{i+1}).  SIGFOLD8.md section 1 proves R_{t,r} h-perfect for all t >= 1, r >= 2 (false-twin
replication preserves h-perfection).  This script checks it exactly for small (t, r):

Part A: twomap.h_facet_report(R_{t,r}) is None (every STAB facet is x_v >= 0, an edge or an
        odd-hole row; facets proposed by qhull, rationalised and checked exactly by twomap).
Part B: control -- h_facet_report(B_{t,r}) (with the hub) returns a non-trivial facet, and that
        facet is checked in rationals: w >= 0 and max_{S stable} w(S) = 1 (brute force), while the
        point x = 1/3 satisfies every clique and odd-hole row of B_{t,r} and has w(x) > 1.
Part C: the proof's key step in exact arithmetic on random rational points x of the h-polytope of
        R_{t,r} (random x >= 0 scaled onto the edge and odd-hole rows): all odd holes are
        transversals, the part-maxima y_i satisfy y_i + y_{i+1} <= 1 and sum y_i <= r, and w.x <= alpha_w for random
        nonnegative integer w (alpha_w by brute force over stable sets).

Imports sigfold6 (blown_wheel) and twomap (h_facet_report, stable_sets, is_induced_odd_hole)
unchanged.  Deterministic log on stdout; timing and peak RSS on stderr.  Refuses -O.
"""
from fractions import Fraction as Fr
from itertools import combinations
from pathlib import Path
import random
import resource
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sigfold6 import blown_wheel                                    # noqa: E402
from twomap import h_facet_report, stable_sets, is_induced_odd_hole  # noqa: E402


def to_adj(n, edges, drop=None):
    """bitmask adjacency on vertices 0..n-1 except `drop`, relabelled 0..n'-1 in order"""
    keep = [v for v in range(n) if v != drop]
    idx = {v: i for i, v in enumerate(keep)}
    adj = [0] * len(keep)
    for u, v in edges:
        if u in idx and v in idx:
            adj[idx[u]] |= 1 << idx[v]
            adj[idx[v]] |= 1 << idx[u]
    return adj, keep


def rim(t, r):
    edges, parts, _ = blown_wheel(t, r)
    n = (2 * r + 1) * t + 1
    adj, keep = to_adj(n, edges, drop=0)
    assert keep == list(range(1, n))
    parts0 = [[v - 1 for v in p] for p in parts]   # relabelled: vertex v -> v-1
    return adj, parts0


def full(t, r):
    edges, parts, _ = blown_wheel(t, r)
    n = (2 * r + 1) * t + 1
    adj, _ = to_adj(n, edges)
    return adj


def cliques_all(adj):
    n = len(adj)
    out = []

    def ext(K, cand, start):
        if K:
            out.append(K)
        for v in range(start, n):
            if cand >> v & 1:
                ext(K | 1 << v, cand & adj[v], v + 1)
    ext(0, (1 << n) - 1, 0)
    return out


def odd_holes(adj):
    """all induced odd cycles of length >= 5 (vertex masks), by DFS over simple paths"""
    n = len(adj)
    found = set()

    def dfs(start, path, mask):
        u = path[-1]
        for v in range(start + 1, n):
            if adj[u] >> v & 1 and not mask >> v & 1:
                dfs(start, path + [v], mask | 1 << v)
        if len(path) >= 5 and len(path) % 2 == 1 and adj[u] >> start & 1:
            if is_induced_odd_hole(adj, mask):
                found.add(mask)
    for s in range(n):
        dfs(s, [s], 1 << s)
    return sorted(found)


def part_a(log, cases):
    for t, r in cases:
        t0 = time.time()
        adj, _ = rim(t, r)
        n = len(adj)
        bad = h_facet_report(adj)
        assert bad is None, (t, r, bad)
        log(f"  R_(t={t},r={r}): n = {n}, stable sets {len(stable_sets(adj))}, every STAB facet is "
            f"x>=0 / edge / odd hole: h-perfect")
        print(f"  [A t={t} r={r}] {time.time() - t0:.1f}s  peak RSS "
              f"{resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024} MB", file=sys.stderr)


def part_b(log, cases):
    for t, r in cases:
        t0 = time.time()
        adj = full(t, r)
        n = len(adj)
        bad = h_facet_report(adj)
        assert bad is not None, (t, r)
        iss = stable_sets(adj)
        assert min(bad) >= 0
        top = max(sum(bad[u] for u in range(n) if S >> u & 1) for S in iss)
        assert top == 1
        third = Fr(1, 3)
        for K in cliques_all(adj):
            assert bin(K).count("1") * third <= 1
        holes = odd_holes(adj)
        for H in holes:
            k = bin(H).count("1")
            assert k * third <= Fr(k - 1, 2)
        wx = sum(bad) * third
        assert wx > 1
        hub_w = bad[0]
        rim_vals = sorted(set(bad[1:]))
        log(f"  B_(t={t},r={r}): n = {n}, a non-clique/non-hole facet w (hub {hub_w}, rim values "
            f"{[str(v) for v in rim_vals]}), max_S w(S) = 1, x = 1/3 obeys all "
            f"{len(cliques_all(adj))} clique and {len(holes)} odd-hole rows, w.x = {wx} > 1")
        print(f"  [B t={t} r={r}] {time.time() - t0:.1f}s", file=sys.stderr)


def part_c(log, cases, trials):
    rng = random.Random(20261224)
    for t, r in cases:
        adj, parts = rim(t, r)
        n = len(adj)
        s = 2 * r + 1
        iss = stable_sets(adj)
        holes = odd_holes(adj)
        # every odd hole of R_{t,r} is a transversal (one vertex per part) -- section 1, step 1
        partof = {v: i for i, p in enumerate(parts) for v in p}
        for H in holes:
            vs = [v for v in range(n) if H >> v & 1]
            assert sorted(partof[v] for v in vs) == list(range(s)), (t, r, vs)
        assert len(holes) == t ** s
        edges = [(u, v) for u in range(n) for v in range(u + 1, n) if adj[u] >> v & 1]
        ok = 0
        while ok < trials:
            # random rational x >= 0, scaled into the h-polytope (edge + hole rows)
            x = [Fr(rng.randint(0, 12), 12) for _ in range(n)]
            sc = Fr(1)
            for u, v in edges:
                if x[u] + x[v] > 0:
                    sc = min(sc, 1 / (x[u] + x[v]))
            for H in holes:
                tot = sum(x[v] for v in range(n) if H >> v & 1)
                if tot > 0:
                    sc = min(sc, Fr(s - 1, 2) / tot)
            x = [xi * sc for xi in x]
            y = [max(x[v] for v in p) for p in parts]
            assert all(y[i] + y[(i + 1) % s] <= 1 for i in range(s))
            assert sum(y) <= r
            for _ in range(5):
                w = [rng.randint(0, 9) for _ in range(n)]
                alpha = max(sum(w[u] for u in range(n) if S >> u & 1) for S in iss)
                W = [sum(w[v] for v in p) for p in parts]
                bound = sum(Wi * yi for Wi, yi in zip(W, y))
                wx = sum(wi * xi for wi, xi in zip(w, x))
                assert wx <= bound <= alpha, (t, r, x, w)
            ok += 1
        log(f"  R_(t={t},r={r}): {len(holes)} odd holes, all transversals; {trials} random points x "
            f"of the h-polytope x 5 weights: w.x <= sum W_i y_i <= alpha_w")


def main():
    t0 = time.time()

    def log(s):
        print(s, flush=True)
    log("SIGFOLD8: is B_{t,r} - hub (C_{2r+1} blown up by independent t-sets) h-perfect?")
    log("")
    log("## Part A: twomap.h_facet_report on R_{t,r} = B_{t,r} - hub (qhull proposals, exact checks)")
    part_a(log, [(1, 2), (2, 2), (1, 3), (1, 4)])
    log("")
    log("## Part B: control, h_facet_report on B_{t,r} (with hub) finds a non-trivial facet")
    part_b(log, [(1, 2), (1, 3)])
    log("")
    log("## Part C: the replication step of section 1 in exact arithmetic")
    part_c(log, [(2, 2), (3, 2), (2, 3)], 40)
    log("")
    log("all assertions passed")
    print(f"total {time.time() - t0:.1f}s  peak RSS "
          f"{resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024} MB", file=sys.stderr)


if __name__ == "__main__":
    main()
