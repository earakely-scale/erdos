"""MOBTERM_LK36 (Erdős #530, BOUND P9bz, t-833850496e): odd-K4 subdivisions in the large pieces of F - (T - v),
for the L = 10 final graph F (MOBTERM_LK20/LK24) and T = mobterm_lk32.T (66 sites), MOBTERM_LK32 section 3 [open].

  1. F is rebuilt by mobterm_lk16.replay_full (unchanged) and checked against its counts 2403/3077.
  2. [exact computation] For every v in T the blocks of F - (T - v) through v (mobterm_lk9.blocks, unchanged) are
     split along clique cutsets (atoms).  An edge cutset {a,b} of a 2-connected graph has deg a, deg b >= 3
     (MOBTERM_LK36.md section 1), so only those edges and the triangles are tried.
     Blocks avoiding v are blocks of F - T, which mobterm_lk32 certifies.
  3. [exact computation] For the 62 sites v with an uncertified atom P on more than EXACT_MAX = 16 vertices,
     mobterm_lk36_k4.json holds six paths; the script checks that they lie in P, form a subdivision of K4 with
     four odd triangles, and use v.  The witnesses were found by search code outside this check (random
     search and a SAT solver).  No solver is used here.
  4. [exact computation] For the other 4 sites an atom on <= 16 vertices has an exact fractional HSTAB vertex.
  5. [exact computation] F - T, which is h-perfect (MOBTERM_LK32), itself contains an odd K4.
Imports are unchanged.  Run: python3 -IB mobterm_lk36.py > mobterm_lk36.log (timing on stderr).
"""
import json
import resource
import sys
import time
from collections import defaultdict
from itertools import combinations
from multiprocessing import get_context
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk32 as lk32     # noqa: E402
import mobterm_lk30 as lk30     # noqa: E402
import mobterm_lk24 as lk24     # noqa: E402
import mobterm_lk16 as lk16     # noqa: E402
import mobterm_lk9 as lk9       # noqa: E402
import mobterm_lk8 as lk8       # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled (no -O)")

T = set(lk32.T)
PAIRS = list(combinations(range(4), 2))
NPROC = 4
G = {}                          # U, nb, data: set once in main, inherited by the forked workers
# an odd K4 inside F - T: six paths for the pairs 01, 02, 03, 12, 13, 23
IN_FT = [[20918, 20154], [20918, 20727, 21109, 19390], [20918, 19199], [20154, 19390], [20154, 19199],
         [19390, 19199]]


def atom_split(P):
    """The pieces P[C ∪ K] for a clique cutset K of the 2-connected graph P, or None if there is none."""
    a = lk24.adj_of(P)
    cands = sorted(tuple(sorted(e)) for e in P if min(len(a[e[0]]), len(a[e[1]])) >= 3)
    cands += [(x, y, z) for x in sorted(a) for y in sorted(a[x]) if y > x for z in sorted(a[x] & a[y]) if z > y]
    for K in cands:
        assert all(v in a[u] for u in K for v in K if u != v)
        cs = lk24.components(a, set(K))
        if len(cs) > 1:
            return [[e for e in P if set(e) <= c | set(K)] for c in cs]
    return None


def atoms_through(v):
    out = []
    for B in lk9.blocks(G["U"] - (T - {v}), G["nb"]):
        B = [tuple(e) for e in B]
        if not any(v in e for e in B):
            continue
        st = [B]
        while st:
            P = st.pop()
            s = atom_split(P)
            if s is None:
                out.append(P)
            else:
                st.extend(s)
    return out


def expand(a, w):
    """Fill in the forced degree-2 vertices of P that the data file leaves out of a path."""
    p = [w[0]]
    for t in w[1:]:
        while t not in a[p[-1]]:
            assert len(p) >= 2 and len(a[p[-1]]) == 2
            (y,) = a[p[-1]] - {p[-2]}
            p.append(y)
        p.append(t)
    return p


def check_odd_k4(a, paths):
    """Exact: the six paths (pairs 01,02,03,12,13,23) form a K4 subdivision in a with four odd triangles."""
    b = [paths[0][0], paths[0][-1], paths[1][-1], paths[2][-1]]
    assert len(paths) == 6 and len(set(b)) == 4
    inner = []
    for (i, j), p in zip(PAIRS, paths):
        assert p[0] == b[i] and p[-1] == b[j] and all(y in a[x] for x, y in zip(p, p[1:]))
        inner += p[1:-1]
    assert len(set(inner)) == len(inner) and not set(inner) & set(b)
    L = dict(zip(PAIRS, (len(p) - 1 for p in paths)))
    assert all(sum(L[q] for q in combinations(t, 2)) % 2 == 1 for t in combinations(range(4), 3))
    return b, sum(L.values())


def work(v):
    """(v, 'large', n, m, branch vertices, #edges of the odd K4) or (v, 'small', n, m, fractional vertex)."""
    size = lambda P: len({x for e in P for x in e})
    at = atoms_through(v)
    bad = [P for P in at if size(P) > lk30.EXACT_MAX and not (size(P) < 100 and lk24.certify(P))]
    if bad:
        assert len(bad) == 1
        a = lk24.adj_of(bad[0])
        paths = [expand(a, w) for w in G["data"][str(v)]]
        b, L = check_odd_k4(a, paths)
        assert any(v in p for p in paths)
        return v, "large", len(a), len(bad[0]), b, L
    for P in sorted(at, key=lambda P: (size(P), sorted(map(sorted, P)))):
        if lk24.certify(P) is None:
            ok, y = lk30.hperfect_exact(P)
            if not ok:
                x = lk30.check_fractional_vertex(P, y)
                return v, "small", len(x), len(P), {s: str(c) for s, c in sorted(x.items()) if c != 0}
    raise AssertionError(f"{v}: every atom is certified")


def controls():
    K4 = lk24.adj_of(PAIRS)
    assert check_odd_k4(K4, [list(p) for p in PAIRS]) == ([0, 1, 2, 3], 6)
    sub = [[0, 9, 1]] + [list(p) for p in PAIRS[1:]]            # one subdivided edge: two even triangles
    try:
        check_odd_k4(lk24.adj_of([(0, 9), (9, 1)] + PAIRS[1:]), sub)
    except AssertionError:
        print("controls: K4 is accepted, K4 with one edge subdivided once is rejected")
        return
    raise RuntimeError("control failed")


def main():
    t0 = time.time()
    controls()
    sites, D, E = lk8.core()
    events, U, Efin, info = lk16.replay_full(sites, E)
    U = set(U)
    assert len(U) == 2403 and len(Efin) == 3077 and len(T) == 66 and T <= U
    nb = defaultdict(set)
    for e in Efin:
        a, b = tuple(e)
        nb[a].add(b); nb[b].add(a)
    print(f"F (mobterm_lk16.replay_full, L = 10): |U∩X| = {len(U)}, |E(F)| = {len(Efin)}; |T| = {len(T)}")
    print(f"   [{time.time() - t0:.0f} s] rebuilt F", file=sys.stderr, flush=True)

    ft = {x: nb[x] - T for x in U - T}
    b, L = check_odd_k4(ft, IN_FT)
    print(f"1. F - T (h-perfect by MOBTERM_LK32) contains an odd K4: branch vertices {b}, {L} edges")

    G.update(U=U, nb=nb, data=json.loads((HERE / "mobterm_lk36_k4.json").read_text()))
    with get_context("fork").Pool(NPROC) as pool:
        res = pool.map(work, sorted(T), chunksize=1)
    large = [r for r in res if r[1] == "large"]
    small = [r for r in res if r[1] == "small"]
    assert {str(r[0]) for r in large} == set(G["data"]) and len(large) + len(small) == len(T)
    print(f"2. sites v whose return leaves an uncertified atom P with > {lk30.EXACT_MAX} vertices: {len(large)}; "
          "each P contains an odd K4 through v")
    for v, _, n, m, b, L in large:
        print(f"   v = {v}: P has {n} vertices, {m} edges; odd K4 with branch vertices {b}, {L} edges")
    print(f"3. the other {len(small)} sites: an atom with an exact fractional HSTAB vertex, F - (T - v) not h-perfect")
    for v, _, n, m, x in small:
        print(f"   v = {v}: atom with {n} vertices, {m} edges; vertex {x} (others 0)")
    print(f"SUMMARY: large-piece sites covered {len(large)}, left 0; small-piece sites {[r[0] for r in small]}")
    rss = [resource.getrusage(w).ru_maxrss for w in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN)]
    print(f"time {time.time() - t0:.0f} s, peak RSS {rss[0]} KiB (largest worker {rss[1]} KiB)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
