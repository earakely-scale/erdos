"""REALIZE at n = 9: every minimal non-h-perfect graph on nine vertices with maximum degree
at most 6, and its realizability by three lengths (a), two recorded pairs (b), and the
one-sum (b_s1) and one-difference (b_d1) variants of (b).

Method (see REALIZE9.md for the proofs of the reductions):
1. realize.census_minimal gives M1..M26, all minimal non-h-perfect graphs on <= 8 vertices.
   A graph on <= 8 vertices is h-perfect iff it has no induced M_k.
2. A 9-vertex graph G is minimal non-h-perfect iff G has no induced M_k (then every G - v is
   h-perfect) and G is not h-perfect (exact cube clipping, realize.clip).
3. Every such G with Delta <= 6 is G' + v for a minimum-degree vertex v, where G' = G - v is
   an h-perfect 8-vertex graph with Delta <= 6. So we extend every such G' (all 12,346
   graphs on 8 vertices are scanned) by a vertex whose degree is the minimum degree of the
   new graph, keep Delta <= 6, connectivity, no induced M_k, an odd hole or antihole
   (otherwise G is perfect, hence h-perfect), dedupe by canonical form, and clip.
4. Each minimal graph is run through realize.realize_one in all six modes.
Stdlib only, exact arithmetic; realize.py, census.py and graphs.py are imported unchanged.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import realize  # noqa: E402  (sets up the search/ and terminal-census/ paths)
from realize import (MODES, certificate, clip, nbrs, realize_one, relaxation_rows,  # noqa: E402
                     stable_indicators)
from graphs import (all_graphs, canon, has_odd_hole_or_antihole, induced,  # noqa: E402
                    is_connected, popcount, to_graph6)

N = 9
FULL = (1 << N) - 1
MAXDEG = 6

M_KEYS = {}          # (k, m, sorted degree sequence) -> set of canonical forms
M_NAME = {}          # canonical form -> name


def sig(adj, mask):
    vs = [v for v in range(len(adj)) if mask >> v & 1]
    degs = sorted(popcount(adj[v] & mask) for v in vs)
    return (len(vs), sum(degs) // 2, tuple(degs))


def induced_ms(adj, masks):
    """Names of the M_k induced on the given vertex subsets (invariant prefilter, then canon)."""
    out = []
    for mask in masks:
        key = sig(adj, mask)
        if key in M_KEYS:
            c = canon(induced(adj, mask))
            if c in M_KEYS[key]:
                out.append(M_NAME[c])
    return out


def subsets(n, sizes, must=None):
    res = []
    for k in sizes:
        for vs in combinations(range(n), k):
            if must is None or must in vs:
                res.append(sum(1 << v for v in vs))
    return res


SUB8 = subsets(8, (6, 7, 8))
SUB9_ALL = subsets(9, (6, 7, 8))
SUB9_NEW = subsets(9, (6, 7, 8), must=8)


def init(minimal):
    for r in minimal:
        c = r["adj"]
        assert canon(c) == c
        M_KEYS.setdefault(sig(c, (1 << len(c)) - 1), set()).add(c)
        M_NAME[c] = r["name"]


def extend(base):
    """All admissible one-vertex extensions of an h-perfect 8-vertex base (Delta <= 6)."""
    deg = [popcount(x) for x in base]
    out = []
    counts = Counter()
    for S in range(1, 1 << 8):
        d = popcount(S)
        if d > MAXDEG:
            continue
        nd = [deg[v] + (S >> v & 1) for v in range(8)]
        if max(nd) > MAXDEG or d > min(nd):
            continue
        adj = tuple(base[v] | ((S >> v & 1) << 8) for v in range(8)) + (S,)
        counts["degree ok"] += 1
        if not is_connected(adj):
            continue
        counts["connected"] += 1
        if induced_ms(adj, SUB9_NEW):
            continue
        counts["no induced M"] += 1
        if not has_odd_hole_or_antihole(adj):
            continue
        counts["imperfect"] += 1
        out.append(canon(adj))
    return out, counts


def work_init(minimal):
    init(minimal)


def classify(g):
    """None if g is h-perfect; else the clip data of a minimal non-h-perfect graph."""
    assert not induced_ms(g, SUB9_ALL)              # minimality, asserted on all subsets
    rows = relaxation_rows(g)
    verts = clip(N, rows)
    stable = stable_indicators(g)
    assert stable <= verts
    if verts == stable:
        return None
    frac = sorted(verts - stable)
    assert all(all(p[:-1]) for p in frac), "minimal graph: full support expected"
    return len(frac), frac[0]


def main():
    out = []

    def log(s):
        print(s, flush=True)
        out.append(s)

    t0 = time.process_time()
    quiet = []
    minimal, stats = realize.census_minimal(quiet.append)
    assert len(minimal) == 26 and [r["n"] for r in minimal].count(8) == 21
    init(minimal)
    log("## Step 1: M1..M26 from realize.census_minimal (asserted 26, 21 of them on 8 vertices)")

    g8 = all_graphs(8)
    assert len(g8) == 12346
    hp = [g for g in g8 if not induced_ms(g, SUB8)]
    # consistency with census: non-h-perfect 8-vertex graphs = 2507 + (8-vertex graphs
    # containing an induced M on fewer vertices are counted there too)
    nonh8 = len(g8) - len(hp)
    assert nonh8 == stats[7][3], (nonh8, stats[7])
    bases = [g for g in hp if max(map(popcount, g)) <= MAXDEG]
    log(f"8-vertex graphs: {len(g8)}; h-perfect (no induced M_k) {len(hp)}; non-h-perfect "
        f"{nonh8} (= REALIZE census, asserted); bases with Delta <= 6: {len(bases)}")

    with Pool(4, initializer=work_init, initargs=(minimal,)) as pool:
        results = pool.map(extend, bases, chunksize=64)
        tally = Counter()
        cands = set()
        for lst, cnt in results:
            tally.update(cnt)
            cands.update(lst)
        cands = sorted(cands)
        classes = pool.map(classify, cands, chunksize=32)
    log("## Step 2: one-vertex extensions (new vertex of minimum degree, Delta <= 6)")
    log(f"extensions passing: degree {tally['degree ok']}, connected {tally['connected']}, "
        f"no induced M_k {tally['no induced M']}, odd hole or antihole {tally['imperfect']}; "
        f"distinct up to isomorphism: {len(cands)}")

    found = []
    for g, cl in zip(cands, classes):
        if cl is None:
            continue
        nfrac, point = cl
        rows = relaxation_rows(g)
        x, w, val, alpha = certificate(g, rows, point)
        found.append(dict(adj=g, g6=to_graph6(g), m=sum(map(popcount, g)) // 2,
                          nfrac=nfrac, x=x, w=w, val=val, alpha=alpha))
    log(f"clipped {len(cands)}: h-perfect {len(cands) - len(found)}, minimal non-h-perfect "
        f"{len(found)}")
    log("")
    log("## Step 3: minimal non-h-perfect graphs on 9 vertices with Delta <= 6")
    for k, r in enumerate(found, 1):
        r["name"] = f"N{k}"
        g = r["adj"]
        edges = [(u, v) for u, v in combinations(range(N), 2) if g[u] >> v & 1]
        degs = sorted(map(popcount, g))
        log(f"{r['name']}: g6 {r['g6']}  m={r['m']}  degrees {degs}  fractional vertices "
            f"{r['nfrac']}  edges {edges}")
        xs = ",".join(str(r["x"][v]) for v in range(N))
        log(f"    certificate x=({xs})  w={tuple(r['w'])}  w.x={r['val']} > alpha_w={r['alpha']}")

    log("")
    log("## Step 4: realizability")
    for r in found:
        log(f"{r['name']} ({r['g6']}):")
        v = {}
        for key in ("a", "b", "b_s1", "b_d1", "one_pair", "two_lengths"):
            line = realize_one(r["adj"], key)
            v[key] = "NOT" not in line
            log("    " + line)
        assert not v["one_pair"] and not v["two_lengths"]
        r["v"] = v

    log("")
    log("## Controls")
    cbar9 = [0] * 9
    for u, v in combinations(range(9), 2):
        if (v - u) % 9 not in (1, 8):
            cbar9[u] |= 1 << v
            cbar9[v] |= 1 << u
    cc = canon(tuple(cbar9))
    names = {r["adj"]: r["name"] for r in found}
    assert cc in names
    for key in MODES:
        assert "NOT" in realize_one(cc, key)
    log(f"complement of C9 is {names[cc]} in the list; NOT realizable in all six modes.")
    w7 = [0] * 8
    for u, v in [(i, (i + 1) % 7) for i in range(7)] + [(7, i) for i in range(7)]:
        w7[u] |= 1 << v
        w7[v] |= 1 << u
    assert induced_ms(tuple(w7), [255]) == ["M26"]
    for key in ("a", "b"):
        assert "NOT" in realize_one(tuple(w7), key)
    log("W7 is M26 and NOT realizable in (a) and (b) (Delta = 7 also excludes it).")
    w5i = [0] * 9
    for u, v in [(i, (i + 1) % 5) for i in range(5)] + [(5, i) for i in range(5)]:
        w5i[u] |= 1 << v
        w5i[v] |= 1 << u
    w5i = tuple(w5i)
    assert "M3" in induced_ms(w5i, SUB9_ALL) and canon(w5i) not in names
    log("W5 plus three isolated vertices contains M3 (= W5) and is excluded as non-minimal.")

    log("")
    log("## Summary")
    for r in found:
        v = r["v"]
        need = []
        if v["b"] and not v["b_s1"]:
            need.append("needs both sums")
        if v["b"] and not v["b_d1"]:
            need.append("needs both differences")
        log(f"{r['name']} {r['g6']}: (a) {'yes' if v['a'] else 'no'}, (b) "
            f"{'yes' if v['b'] else 'no'}, b_s1 {'yes' if v['b_s1'] else 'no'}, b_d1 "
            f"{'yes' if v['b_d1'] else 'no'}" + (f" [{', '.join(need)}]" if need else ""))
    log(f"Totals: minimal {len(found)}; (a) yes {sum(r['v']['a'] for r in found)}; "
        f"(b) yes {sum(r['v']['b'] for r in found)}; b_s1 yes "
        f"{sum(r['v']['b_s1'] for r in found)}; b_d1 yes {sum(r['v']['b_d1'] for r in found)}")


if __name__ == "__main__":
    main()
