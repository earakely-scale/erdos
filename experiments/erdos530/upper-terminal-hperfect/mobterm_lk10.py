"""MOBTERM_LK10: which L = 11 hosts can end with X inside U, and what their extra edges on X do.  Run python3 -IB mobterm_lk10.py.

Imports mobterm, mobterm_lk, mobterm_lk3, mobterm_lk4 and reach_fastrefine unchanged.

Part A (on the source of reach_fastrefine.refine): an active four-set dies only through kill(), which is called
from add_edge (an edge inside it), add_triple (a stored triple inside it) and remove (a vertex of it leaves U).
The run stops only when el4 is empty, i.e. every pair is in < T4 active four-sets.  Hence, in ANY host whose run
ends with X inside U, with no triple ever stored inside X, the final graph H' on X satisfies (N): every pair of X
lies in < T4 additive four-sets on X that contain no edge of H'.

Part B (exact, on X = ep2.embed_mobius(11,11,9,5,5,30,5)): the heavy pairs P_X (>= T4 G[X]-edge-free additive
four-sets on X) and their excess x_p = load - (T4 - 1).

Part C (exact): with H' = G[X] + S', the covering problem (N).  An LP lower bound on |S'| over all pairs of X;
exact 138-edge covers over all pairs (mobterm_lk10_S138.txt) and inside P_X (mobterm_lk10_S138P.txt); the
relaxed MILP lower bound 135 inside P_X; the pairs forced into every cover with |S'| <= 138.

Part D (exact + paper): odd cycles.  Every vertex of X lies in the one non-bipartite block of G[X].  For S' inside
P_X, some forced pair p = (a, a + 2D) closes the triangle a, a + D, a + 2D, and G[X] minus it is non-bipartite, so H'
has two vertex-disjoint odd cycles.  The same short-odd-cycle test is run on LK6's S and on both covers above.
"""
import inspect
import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled (no -O)")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))   # python3 -I leaves the script folder off sys.path
import numpy as np
import scipy.sparse as sp
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

import mobterm
import mobterm_lk
import mobterm_lk3
import mobterm_lk4
import reach_fastrefine

K = 11
L = 11


def part_a():
    src = inspect.getsource(reach_fastrefine.refine)
    assert src.count("alive[i] = False") == 1                       # only kill() marks a four-set dead
    assert "    def kill(i):\n        if not alive[i]:\n            return\n        alive[i] = False" in src
    assert src.count("kill(i)") == 4                                 # add_triple, remove, add_edge (+ def)
    assert "            if alive[i] and c in quads[i]:\n                kill(i)" in src          # add_triple
    assert "        for i in by_vert[v]:\n            if alive[i]: kill(i)" in src              # remove
    assert "        for i in by_pair[(min(a, b), max(a, b))]:\n            if alive[i]: kill(i)" in src  # add_edge
    assert "pair_q[p] -= 1\n            if pair_q[p] < T4: el4.discard(p)" in src
    assert "        if el4:" in src and "        break\n    E = {" in src             # stops only with el4 empty
    # edges between vertices of U are never deleted: adj shrinks only in remove()
    assert src.count("adj[z].discard(v)") == 1 and src.count("adj[v] = set()") == 1
    assert src.index("    def remove(v):") < src.index("adj[z].discard(v)") < src.index("    def record(vs):")
    print("Part A: a four-set dies only by an edge inside it, a stored triple inside it, or a vertex leaving U; "
          "the run stops only with el4 empty.  So any host ending with X inside U and no triple stored inside X "
          "has (N): every pair of X in < T4 H'-edge-free additive four-sets on X", flush=True)


def part_b():
    *_, sites, sums_used, lengths, _ = mobterm.ep2.embed_mobius(K, K, 9, 5, 5, 30, 5)
    D = lengths[1]
    assert len(sites) == 2473 and sums_used == [0, 5] and D == 191
    E = mobterm_lk4.induced_edges(sites, 5, D)
    assert len(E) == 2583
    T1, T2, T3, T4, T5 = mobterm.thresholds(L, "final")
    assert (T1, T4) == (11, 1936)
    sums, diffs = mobterm_lk.site_counts(sites)
    cand = mobterm_lk3.heavy_pairs(sites, sums, diffs, T4)
    assert len(cand) == 395
    load, pool = {}, set()
    for a, b in cand:
        qs = [q for q in mobterm_lk4.quads_through(sites, a, b) if not mobterm_lk4.has_edge(tuple(sorted(q)), E)]
        load[(a, b)] = len(qs)
        pool.update(qs)
    PX = [p for p in cand if load[p] >= T4]
    x = {p: load[p] - (T4 - 1) for p in PX}
    xs = sorted(x.values())
    print(f"Part B: |X|={len(sites)}, |E(G[X])|={len(E)}, D={D}, T1={T1}, T4={T4}; {len(cand)} pairs with >= T4 "
          f"four-sets on X, |P_X|={len(PX)} with >= T4 G[X]-edge-free ones; pool {len(pool)} four-sets", flush=True)
    print(f"  excess x_p: min {xs[0]}, median {xs[len(xs) // 2]}, max {xs[-1]}, total {sum(xs)}; "
          f"differences of P_X {Counter(b - a for a, b in PX).most_common()}", flush=True)
    return sites, E, D, T1, T4, cand, pool, PX, x


def coefficients(pool, PX):
    """c[p][e] = number of pool four-sets containing the heavy pair p and the other pair e (at most 3)."""
    ps = set(PX)
    c = defaultdict(Counter)
    for q in pool:
        prs = list(combinations(sorted(q), 2))
        for p in prs:
            if p in ps:
                for e in prs:
                    if e != p:
                        c[p][e] += 1
    return c


def cover_model(PX, x, c, only=None):
    cols, rows, cc, vals = {}, [], [], []
    for i, p in enumerate(PX):
        for e, k in list(c[p].items()) + [(p, x[p])]:
            if only is not None and e not in only:
                continue
            j = cols.setdefault(e, len(cols))
            rows.append(i); cc.append(j); vals.append(min(k, x[p]))
    A = sp.csr_matrix((vals, (rows, cc)), shape=(len(PX), len(cols)))
    return cols, A, np.array([x[p] for p in PX], float)


def degree_rows(cols, E, T1):
    deg = Counter(v for e in E for v in e)
    vr, vc, vid = [], [], {}
    for e, j in cols.items():
        for v in e:
            vr.append(vid.setdefault(v, len(vid))); vc.append(j)
    B = sp.csr_matrix((np.ones(len(vr)), (vr, vc)), shape=(len(vid), len(cols)))
    return LinearConstraint(B, lb=-np.inf, ub=np.array([T1 - 1 - deg[v] for v in vid], float))


def adjacency(E, S=()):
    adj = defaultdict(set)
    for e in E:
        u, v = tuple(e); adj[u].add(v); adj[v].add(u)
    for u, v in S:
        adj[u].add(v); adj[v].add(u)
    return adj


def bipartite_minus(adj, rem):
    col = {}
    for r in adj:
        if r in rem or r in col:
            continue
        col[r] = 0; st = [r]
        while st:
            u = st.pop()
            for w in adj[u]:
                if w in rem:
                    continue
                if w not in col:
                    col[w] = 1 - col[u]; st.append(w)
                elif col[w] == col[u]:
                    return False
    return True


def short_bad(E, S):
    """Triangles and 5-cycles C of G[X] + S through an S-edge with G[X] - V(C) non-bipartite (then every H'
    containing C's S-edges has two vertex-disjoint odd cycles).  Returns the list of C's S-edge sets."""
    g = adjacency(E)
    adj = adjacency(E, S)
    Ss = {frozenset(e) for e in S}
    cyc = {}
    for u, v in S:
        for w in adj[u] & adj[v]:
            cyc.setdefault(frozenset((u, v, w)), [(u, v), (v, w), (w, u)])
        for a in adj[v] - {u}:
            for b in adj[a] - {u, v}:
                for c in (adj[b] & adj[u]) - {v, a}:
                    cyc.setdefault(frozenset((u, v, a, b, c)), [(u, v), (v, a), (a, b), (b, c), (c, u)])
    out = []
    for C, es in sorted(cyc.items(), key=lambda t: sorted(t[0])):
        if not bipartite_minus(g, C):
            out.append(sorted(tuple(sorted(e)) for e in es if frozenset(e) in Ss))
    return out


def blocks_nonbipartite_cover(E, sites):
    """Vertices lying in a non-bipartite block of G[X] (= vertices on some odd cycle)."""
    adj = adjacency(E)
    disc, low, out, st, t = {}, {}, set(), [], [0]
    for r in sites:
        if r in disc:
            continue
        disc[r] = low[r] = t[0]; t[0] += 1
        stack = [(r, None, iter(sorted(adj[r])))]
        while stack:
            u, par, it = stack[-1]
            moved = False
            for w in it:
                if w == par:
                    continue
                if w not in disc:
                    disc[w] = low[w] = t[0]; t[0] += 1
                    st.append((u, w)); stack.append((w, u, iter(sorted(adj[w])))); moved = True
                    break
                if disc[w] < disc[u]:
                    low[u] = min(low[u], disc[w]); st.append((u, w))
            if moved:
                continue
            stack.pop()
            if stack:
                p = stack[-1][0]
                low[p] = min(low[p], low[u])
                if low[u] >= disc[p]:
                    comp = []
                    while True:
                        e = st.pop(); comp.append(e)
                        if e == (p, u):
                            break
                    vs = {v for e in comp for v in e}
                    if not bipartite_minus(adjacency([frozenset(e) for e in comp]), set()):
                        out |= vs
    return out


def check_cover(sites, E, T1, T4, cand, S):
    H = E | {frozenset(p) for p in S}
    assert len(H) == len(E) + len(S)
    worst = max(mobterm_lk3.edge_free_pair_load(sites, H, a, b) for a, b in cand)
    deg = Counter(v for e in H for v in e)
    assert worst < T4 and max(deg.values()) < T1
    return worst, max(deg.values()), sum(1 for C in short_bad(E, S) if len(C) == 1)


def part_c(sites, E, D, T1, T4, cand, pool, PX, x, c):
    cols, A, b = cover_model(PX, x, c)
    r = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-b, bounds=(0, 1), method="highs")
    assert r.status == 0 and 89.0 < r.fun < 89.1
    print(f"Part C: covering LP over all {len(cols)} pairs of X in a pool four-set with a heavy pair: "
          f"min {r.fun:.2f}, so every S' satisfying (N) has |S'| >= {int(np.ceil(r.fun - 1e-9))}", flush=True)
    def read(name):
        return [tuple(map(int, ln.split())) for ln in (HERE / name).read_text().split("\n") if ln]
    S138 = read("mobterm_lk10_S138.txt")
    worst, md, _ = check_cover(sites, E, T1, T4, cand, S138)
    assert len(S138) == 138 == len(set(S138))
    print(f"  mobterm_lk10_S138.txt: |S'|=138 satisfies (N) exactly (worst load {worst} < {T4}), max H'-degree {md} "
          f"< {T1}; {sum(1 for p in S138 if p not in set(PX))} of its pairs lie outside P_X; differences "
          f"{Counter(b_ - a_ for a_, b_ in S138).most_common()}", flush=True)
    ps = set(PX)
    colsP, AP, bP = cover_model(PX, x, c, only=ps)
    rP = milp(np.ones(len(colsP)), constraints=[LinearConstraint(AP, lb=bP, ub=np.inf), degree_rows(colsP, E, T1)],
              integrality=np.ones(len(colsP)), bounds=Bounds(0, 1))
    assert rP.status == 0 and round(rP.fun) == 135
    S138P = read("mobterm_lk10_S138P.txt")
    worst, md, _ = check_cover(sites, E, T1, T4, cand, S138P)
    assert len(S138P) == 138 == len(set(S138P)) and set(S138P) <= ps
    print(f"  S' inside P_X: the relaxed MILP (a four-set killed by two chosen edges counted twice, so a lower bound) "
          f"has optimum {round(rP.fun)}; mobterm_lk10_S138P.txt is an exact cover inside P_X with |S'|=138 (worst "
          f"load {worst}, max degree {md}).  So 135 <= min |S'| <= 138 there, against 187 for LK6's host", flush=True)
    # pairs forced into every cover with |S'| <= B: p not in S' gets at most adj_p kills from edges meeting p
    # (at most T1-1-deg_G(v) new edges at each end v, each killing <= c[p][e]) plus one kill per disjoint edge
    deg = Counter(v for e in E for v in e)
    margin = {}
    for p in PX:
        tot = 0
        for v in p:
            ks = sorted((min(k, x[p]) for e, k in c[p].items() if v in e), reverse=True)
            tot += sum(ks[:T1 - 1 - deg[v]])
        margin[p] = x[p] - tot
    F = sorted(p for p in PX if margin[p] > 138)
    print(f"  forced pairs: {len(F)} pairs of P_X lie in every S' with |S'| <= 138 (margin x_p - adj_p > 138), "
          f"largest margin {max(margin.values())}; the forced set alone gives {len(short_bad(E, F))} short bad odd "
          f"cycles", flush=True)
    return S138, S138P


def part_d(sites, E, D, PX, x, c, S138, S138P):
    W = blocks_nonbipartite_cover(E, sites)
    assert W == set(sites)
    print(f"Part D: all {len(W)} vertices of X lie in a non-bipartite block of G[X], so no odd cycle of any H' "
          f"misses every odd cycle of G[X]; the test that matters is two vertex-disjoint odd cycles in H'", flush=True)
    ps = set(PX)
    forced = sorted(p for p in PX if x[p] > sum(min(k, x[p]) for e, k in c[p].items() if e in ps))
    g = adjacency(E)
    tri_forced = []
    for a, b in forced:
        if b - a == 2 * D and a + D in g[a] and b in g[a + D]:
            assert not bipartite_minus(g, {a, a + D, b})
            tri_forced.append((a, b))
    assert tri_forced
    print(f"  S' inside P_X: {len(forced)} pairs p have x_p > sum over other pairs e of P_X of min(c_pe, x_p), so lie "
          f"in every such cover; {len(tri_forced)} of them, e.g. {tri_forced[0]}, are (a, a+2D) with a, a+D, a+2D "
          f"a triangle of G[X]+p and G[X] minus it non-bipartite.  So every S' inside P_X satisfying (N) gives H' two "
          f"vertex-disjoint odd cycles", flush=True)
    S6 = [tuple(map(int, ln.split())) for ln in (HERE / "mobterm_lk6_S_L11.txt").read_text().split("\n") if ln]
    for name, S in (("LK6 S (187)", S6), ("S138P (inside P_X)", S138P), ("S138", S138)):
        bad = short_bad(E, S)
        print(f"  {name}: {len(bad)} triangles/5-cycles C through S' with G[X]-V(C) non-bipartite "
              f"({sum(1 for C in bad if len(C) == 1)} use one S' edge); first {bad[0]}", flush=True)


def main():
    part_a()
    sites, E, D, T1, T4, cand, pool, PX, x = part_b()
    c = coefficients(pool, PX)
    S138, S138P = part_c(sites, E, D, T1, T4, cand, pool, PX, x, c)
    part_d(sites, E, D, PX, x, c, S138, S138P)
    print("ALL CHECKS PASSED", flush=True)


if __name__ == "__main__":
    main()
