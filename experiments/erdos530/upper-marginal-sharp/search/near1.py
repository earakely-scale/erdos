#!/usr/bin/env python3
"""Exact near-q = 1 test of (C_max) (Erdős #530, t-7bc29bae07; the test of founder 39917 in t-082a71beaf).

Notation as in NOTES.md: retention q, eps = 1 - q, c = q/(2-q), a maximum rule f, p_v = P(v in f(X)).
For a normalized nontrivial STAB(G) facet w.x <= 1 put D(eps) = 1 - sum_v w_v p_v^2 / c.
(C_max) at q is D >= 0 for every rule and facet.

Series. p_v = sum_S eps^|S| (1-eps)^(n-|S|) [v in f(V - S)], and 1/c = (1+eps)/(1-eps), so D is a power
series in eps whose coefficients through eps^j depend only on f on the sets V - S with |S| <= j.
D(0) = 1 - w(f(V)), so only facets tight at I = f(V) matter near q = 1.

Layer j. With P_v^(0) = [v in I], the eps^j coefficient is
    D_j = Base_j - 2 sum_{|S| = j} w(I cap f(V - S)),
where Base_j depends only on layers < j (proof: the only layer-j term of [p_v^2 (1+eps)/(1-eps)]_j is
2 P_v^(0) P_v^(j), and P_v^(j) = N_v(j) + (layers < j)). The script checks this identity at every layer.

Rules. As in cmax_search.py, the maximum of the clique value over all maximum rules is attained at a
rule "maximum cardinality, then largest a-weight" for a generic a > 0. Here the DFS decides f(V - S)
layer by layer (|S| = 0, 1, ..., K) and keeps only choices realised by some a > 0: the strict system
a(f(X)) > a(T), T in M(X), is checked by an exact simplex in Fractions (a = 1 + b, b >= 0, rows >= 1).

Settling. In layer j a live facet is settled positive as soon as Base_j - 2(decided + max possible over
the undecided sets) > 0; then every extension has leading order j and positive leading coefficient.
A facet whose D_j < 0 at the end of a layer is a violation candidate (any extension of the partial
rule gives D < 0 for small eps); it is completed to a full rule and rechecked by a direct exact
computation of p over all subsets at a concrete rational q. Facets with D_0 = ... = D_K = 0 are
undecided at K.

Output per graph: max leading order over (I, rule, facet), counts of settled (I, facet) pairs by the
max leading order over the rules, undecided cells, violations.
"""
import argparse, itertools, json, os, sys, time
from fractions import Fraction as Fr
from math import comb, gcd

HERE = os.path.dirname(os.path.abspath(__file__))


def popcount(x):
    return bin(x).count("1")


def indep_sets(adj):
    n = len(adj)
    out = [0]
    for v in range(n):  # extend by vertices in increasing order
        out += [S | 1 << v for S in out if not (adj[v] & S) and S < (1 << v)]
    return sorted(set(out))


def bits(m):
    v = 0
    while m:
        if m & 1:
            yield v
        m >>= 1
        v += 1


# ---------------------------------------------------------------- exact LP feasibility

def lp_feasible(rows, n):
    """Feasibility of {b >= 0 : r.b >= 1 for r in rows}, exactly. A float simplex proposes b; it is
    accepted only if the exact rational b (Fraction of each float) satisfies every row r.b > 0 exactly,
    which is enough because the system is homogeneous in a = 1 + b (rows have r.1 = 0), so a feasible
    point of the strict system rescales to the normalized one. Otherwise the exact simplex decides."""
    if not rows:
        return [Fr(0)] * n
    bf = _simplex(rows, n, float)
    if bf is not None:
        b = [Fr(x) if x > 0 else Fr(0) for x in bf]
        mins = min(sum(r[k] * b[k] for k in range(n)) for r in rows)
        if mins > 0:
            CNT["float_ok"] = CNT.get("float_ok", 0) + 1
            return [x / mins for x in b]  # now r.b >= 1 for every row, exactly
    CNT["exact_lp"] = CNT.get("exact_lp", 0) + 1
    return _simplex(rows, n, Fr)


def _simplex(rows, n, num):
    """Phase I simplex with Bland's rule over the number type num (Fraction: exact; float: a proposal,
    tolerance 1e-9). Returns b or None if (num-)infeasible."""
    tol = 0 if num is Fr else 1e-9
    m = len(rows)
    # columns: b_0..b_{n-1}, s_0..s_{m-1} (surplus), t_0..t_{m-1} (artificial)
    N = n + 2 * m
    T = []
    for i, r in enumerate(rows):
        row = [num(x) for x in r] + [num(0)] * (2 * m) + [num(1)]
        row[n + i] = num(-1)
        row[n + m + i] = num(1)
        T.append(row)
    basis = [n + m + i for i in range(m)]
    # objective: minimize sum t  ->  reduced costs z_j = -sum_i T[i][j] for non-artificial j
    obj = [num(0)] * (N + 1)
    for i in range(m):
        for j in range(N + 1):
            if j < n + m or j == N:
                obj[j] -= T[i][j]
    while True:
        # entering: smallest index with negative reduced cost (Bland)
        e = next((j for j in range(N) if obj[j] < -tol), None)
        if e is None:
            break
        best, li = None, None
        for i in range(m):
            if T[i][e] > tol:
                ratio = T[i][N] / T[i][e]
                if best is None or ratio < best or (ratio == best and basis[i] < basis[li]):
                    best, li = ratio, i
        if li is None:
            raise RuntimeError("unbounded phase I (impossible)")
        piv = T[li][e]
        T[li] = [x / piv for x in T[li]]
        for i in range(m):
            if i != li and T[i][e] != 0:
                f = T[i][e]
                Ti, Tl = T[i], T[li]
                T[i] = [Ti[j] - f * Tl[j] for j in range(N + 1)]
        if obj[e] != 0:
            f = obj[e]
            obj = [obj[j] - f * T[li][j] for j in range(N + 1)]
        basis[li] = e
    if obj[N] < -tol or obj[N] > tol:  # -(min sum t) != 0
        return None
    b = [num(0)] * n
    for i, bj in enumerate(basis):
        if bj < n:
            b[bj] = T[i][N]
    if num is Fr and not all(sum(r[k] * b[k] for k in range(n)) >= 1 for r in rows):
        raise RuntimeError("LP solution check failed")
    return b


CNT = {"lp": 0, "cycle": 0, "witness": 0}


class Cone:
    """Strict system a(J) > a(T) for pairs (J, T) of vertex sets, a > 0, with an exact witness a
    (all rows > 0). Infeasibility is detected first by a cycle in the pair relation (a telescoping
    Farkas certificate), otherwise by the exact simplex."""

    def __init__(self, n):
        self.n = n
        self.pairs = frozenset()
        self.succ = {}  # J -> set of T with a(J) > a(T) recorded
        self.a = (1,) * n

    def weight(self, S):
        return sum(self.a[k] for k in bits(S))

    def reaches(self, x, y):
        seen, stack = {x}, [x]
        while stack:
            u = stack.pop()
            if u == y:
                return True
            for t in self.succ.get(u, ()):
                if t not in seen:
                    seen.add(t)
                    stack.append(t)
        return False

    def try_add(self, J, Ts):
        """Add a(J) > a(T) for T in Ts. Returns the extended Cone or None if infeasible."""
        new = [(J, T) for T in Ts if (J, T) not in self.pairs]
        if not new:
            return self
        for _, T in new:
            if self.reaches(T, J):
                CNT["cycle"] += 1
                return None
        c = Cone.__new__(Cone)
        c.n, c.pairs = self.n, self.pairs | frozenset(new)
        c.succ = dict(self.succ)
        c.succ[J] = set(c.succ.get(J, ())) | {T for _, T in new}
        if all(self.weight(J) > self.weight(T) for _, T in new):
            CNT["witness"] += 1
            c.a = self.a
            return c
        # witness pool: earlier exact witnesses (integer vectors), checked exactly on every pair
        for k, a in enumerate(POOL):
            if len(a) == self.n and all(wsum(a, J2) > wsum(a, T2) for J2, T2 in new) and \
                    all(wsum(a, J2) > wsum(a, T2) for J2, T2 in c.pairs):
                CNT["pool"] = CNT.get("pool", 0) + 1
                if k > 8:
                    POOL.insert(0, POOL.pop(k))
                c.a = a
                return c
        CNT["lp"] += 1
        n = self.n
        rows = sorted({row(J2, T2, n) for J2, T2 in c.pairs})
        # cutting planes: solve on a few rows, add the rows the solution violates, repeat; an
        # infeasible subsystem proves the whole system infeasible, a solution of the whole is checked
        newr = {row(J, T, n) for _, T in new}
        old = sorted((r for r in rows if r not in newr), key=lambda r: sum(r[k] * self.a[k] for k in range(n)))
        active = sorted(newr) + old[:n]
        while True:
            CNT["lpsub"] = CNT.get("lpsub", 0) + 1
            b = lp_feasible(active, n)
            if b is None:
                CNT["lpinf"] = CNT.get("lpinf", 0) + 1
                return None
            viol = [r for r in rows if sum(r[k] * b[k] for k in range(n)) < 1]
            if not viol:
                break
            active += viol
        a = [1 + x for x in b]
        L = 1
        for x in a:
            L = L * x.denominator // gcd(L, x.denominator)
        c.a = tuple(int(x * L) for x in a)
        POOL.insert(0, c.a)
        del POOL[64:]
        return c


POOL = []


def wsum(a, S):
    return sum(a[k] for k in bits(S))


def row(J, T, n):
    return tuple(((J >> k) & 1) - ((T >> k) & 1) for k in range(n))


# ---------------------------------------------------------------- facets

def stab_facets(adj, isets):
    """Normalized nontrivial facets w.x <= 1 of STAB(G): proposed by qhull (numpy/scipy), then
    rationalized and checked exactly: w >= 0, max over independent sets of w(I) = 1, and the tight
    independent vectors have rank n (so w.x <= 1 is a facet)."""
    import numpy as np
    from scipy.spatial import ConvexHull
    n = len(adj)
    pts = np.array([[(S >> u) & 1 for u in range(n)] for S in isets], dtype=float)
    hull = ConvexHull(pts)
    out = {}
    for eq in hull.equations:
        nrm, off = eq[:-1], eq[-1]
        if off > -1e-9 or nrm.min() < -1e-9:
            continue
        w = tuple(max(Fr(float(t / -off)).limit_denominator(1000), Fr(0)) for t in nrm)
        out[w] = True
    facets = []
    for w in out:
        top = max(sum(w[u] for u in bits(S)) for S in isets)
        if top != 1:
            raise RuntimeError(f"facet rationalization failed: {w} max {top}")
        tight = [S for S in isets if sum(w[u] for u in bits(S)) == 1]
        if rank01(tight, n) != n:
            raise RuntimeError(f"not a facet: {w}")
        facets.append(w)
    # completeness (exact): every independent-set vertex is in the polytope cut out by the facets and
    # x >= 0, and each unit vector e_v is tight for some facet... (completeness of qhull is not
    # re-proved here; see NOTES "What is exact").
    return sorted(facets)


def is_clique_facet(adj, w):
    K = [v for v, x in enumerate(w) if x != 0]
    return all(x in (0, 1) for x in w) and all(adj[u] >> v & 1 for u in K for v in K if u != v)


def rank01(sets, n):
    rows = [[Fr((S >> k) & 1) for k in range(n)] for S in sets]
    r = 0
    for col in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                f = rows[i][col] / rows[r][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


# ---------------------------------------------------------------- series

def binom_row(n):
    return [[comb(n - s, i - s) * (-1) ** (i - s) if i >= s else 0 for i in range(n + 1)] for s in range(n + 1)]


def p_coeffs(N, n, K, B):
    """Coefficients P^(0..K) of p_v from the counts N[s] (s <= K)."""
    return [sum(N[s] * B[s][i] for s in range(i + 1)) for i in range(K + 1)]


def D_coeffs(w, Nv, n, K, B):
    """eps^0..eps^K coefficients of D = 1 - sum_v w_v p_v^2 (1+eps)/(1-eps); Nv[v][s] counts."""
    g = [1] + [2] * K
    D = [Fr(0)] * (K + 1)
    D[0] = Fr(1)
    for v, wv in enumerate(w):
        if wv == 0:
            continue
        P = p_coeffs(Nv[v], n, K, B)
        sq = [sum(P[t] * P[i - t] for t in range(i + 1)) for i in range(K + 1)]
        for j in range(K + 1):
            D[j] -= wv * sum(sq[i] * g[j - i] for i in range(j + 1))
    return D


# ---------------------------------------------------------------- the layered DFS

class Graph:
    def __init__(self, adj):
        self.adj = tuple(adj)
        self.n = n = len(adj)
        self.full = (1 << n) - 1
        self.isets = indep_sets(adj)
        self._fam = {}

    def fam(self, X):
        """(alpha(X), maximum independent subsets of X)."""
        r = self._fam.get(X)
        if r is None:
            sub = [S for S in self.isets if S & ~X == 0]
            al = max(popcount(S) for S in sub)
            r = (al, [S for S in sub if popcount(S) == al])
            self._fam[X] = r
        return r


def test_graph(adj, K, facets=None, want_cells=False):
    G = Graph(adj)
    n = G.n
    if facets is None:
        facets = stab_facets(adj, G.isets)
    # clique facets x(K) <= 1 hold for every rule at every q (../NOTES.md §5: the clique value holds for
    # every rule on a complete graph, and p restricted to K is the marginal of a randomized rule on K)
    nclique = sum(1 for w in facets if is_clique_facet(adj, w))
    facets = [w for w in facets if not is_clique_facet(adj, w)]
    B = binom_row(n)
    alpha, MV = G.fam(G.full)
    layers = [[S for S in range(1 << n) if popcount(S) == j] for j in range(K + 1)]
    stats = {"facets": len(facets), "clique_facets": nclique, "I": 0, "nodes": 0, "lp": 0, "settled": {}, "undecided": [], "violations": [],
             "maxorder": 0}
    # per (I, facet): max leading order over rules (or 'U' if undecided somewhere)
    lead = {}

    for I in MV:
        live0 = [fi for fi, w in enumerate(facets) if sum(w[u] for u in bits(I)) == 1]
        if not live0:
            continue
        stats["I"] += 1
        cone = Cone(n).try_add(I, [T for T in MV if T != I])
        assert cone is not None
        # choice: dict S -> f(V - S)
        choice = {0: I}

        def wI(fi, J):
            w = facets[fi]
            return sum(w[u] for u in bits(I & J))

        def counts():
            Nv = [[0] * (K + 1) for _ in range(n)]
            for S, J in choice.items():
                s = popcount(S)
                for v in bits(J):
                    Nv[v][s] += 1
            return Nv

        def record(fi, order):
            key = (I, fi)
            old = lead.get(key, 0)
            if old != "U":
                lead[key] = max(old, order)
            stats["maxorder"] = max(stats["maxorder"], order)

        def layer(j, live, cone):
            """Decide layer j (j >= 1) for the live facets, then recurse."""
            stats["nodes"] += 1
            if not live:
                return
            if j > K:
                for fi in live:
                    lead[(I, fi)] = "U"
                    if want_cells or len(stats["undecided"]) < 50:
                        stats["undecided"].append({"I": I, "facet": [str(x) for x in facets[fi]],
                                                   "rule": {str(S): J for S, J in sorted(choice.items())},
                                                   "a": [str(x) for x in cone.a]})
                return
            # Base_j per live facet: D_j with N(j) = 0
            Nv = counts()
            base = {fi: D_coeffs(facets[fi], Nv, n, j, B)[j] for fi in live}
            sets = layers[j]
            forced, free = [], []
            for S in sets:
                if S & I == 0:
                    forced.append((S, I))
                    continue
                al, M = G.fam(G.full & ~S)
                # heredity: a decided proper subset S' with f(V - S') = J, J cap S = 0 and same alpha
                J = None
                for Sp, Jp in choice.items():
                    if Sp & ~S == 0 and Jp & S == 0 and popcount(Jp) == al:
                        J = Jp
                        break
                if J is not None:
                    forced.append((S, J))
                else:
                    free.append((S, M))
            for S, J in forced:
                choice[S] = J
            acc0 = {fi: sum(wI(fi, J) for _, J in forced) for fi in live}
            # max/min possible contribution of each free set per facet
            mx = {fi: [max(wI(fi, T) for T in M) for _, M in free] for fi in live}
            suf = {fi: [sum(mx[fi][k:]) for k in range(len(free) + 1)] for fi in live}

            def rec(k, live_k, acc, cone):
                stats["nodes"] += 1
                # settle facets whose lower bound is already positive
                still = []
                for fi in live_k:
                    lo = base[fi] - 2 * (acc[fi] + suf[fi][k])
                    if lo > 0:
                        record(fi, j)
                    else:
                        still.append(fi)
                if not still:
                    return
                if k == len(free):
                    nxt = []
                    for fi in still:
                        Dj = base[fi] - 2 * acc[fi]
                        if Dj > 0:
                            record(fi, j)
                        elif Dj < 0:
                            stats["violations"].append({"I": I, "facet": [str(x) for x in facets[fi]], "order": j,
                                                        "Dj": str(Dj), "a": [str(x) for x in cone.a],
                                                        "rule": {str(S): J for S, J in sorted(choice.items())}})
                            record(fi, j)
                        else:
                            nxt.append(fi)
                    # self-check of the layer identity on the full counts
                    Nv2 = counts()
                    for fi in still:
                        full = D_coeffs(facets[fi], Nv2, n, j, B)[j]
                        assert full == base[fi] - 2 * acc[fi], "layer identity failed"
                    layer(j + 1, nxt, cone)
                    return
                S, M = free[k]
                # a decided set whose family contains M and whose choice lies in M forces the choice
                forcedT = None
                for Sp, Jp in choice.items():
                    if Jp in M and set(M) <= set(G.fam(G.full & ~Sp)[1]):
                        forcedT = Jp
                        break
                opts = [forcedT] if forcedT is not None else sorted(M, key=lambda T: -cone.weight(T))
                for T in opts:
                    c2 = cone.try_add(T, [U for U in M if U != T])
                    if c2 is None:
                        continue
                    choice[S] = T
                    acc2 = {fi: acc[fi] + wI(fi, T) for fi in still}
                    rec(k + 1, still, acc2, c2)
                    del choice[S]

            rec(0, live, acc0, cone)
            for S, _ in forced:
                del choice[S]

        # layer 0: D_0 = 1 - w(I) = 0 for live facets
        layer(1, live0, cone)

    for key, o in lead.items():
        stats["settled"][str(o)] = stats["settled"].get(str(o), 0) + 1
    return stats


# ---------------------------------------------------------------- triangle-free graphs (alpha = 2 complements)

def _gr():
    sys.path.insert(0, HERE)
    import graphs
    return graphs


def cell_sig(adj, cells):
    masks = [sum(1 << v for v in c) for c in cells]
    return tuple((len(c), tuple(popcount(adj[c[0]] & m) for m in masks)) for c in cells)


def invariant(adj):
    """Relabelling-invariant key: the equitable refinement of the unit partition and the sorted
    multiset of refinements after individualizing each vertex."""
    Gr = _gr()
    n = len(adj)
    base = Gr.refine(adj, [list(range(n))])
    ind = []
    for i, c in enumerate(base):
        for v in c:
            rest = [u for u in c if u != v]
            cells = Gr.refine(adj, base[:i] + [[v]] + ([rest] if rest else []) + base[i + 1:])
            ind.append(cell_sig(adj, cells))
    return (cell_sig(adj, base), tuple(sorted(ind)))


def isomorphic(g, h):
    """Exact isomorphism test: individualization-refinement backtracking on both graphs at once."""
    Gr = _gr()
    n = len(g)

    def rec(cg, ch):
        cg, ch = Gr.refine(g, cg), Gr.refine(h, ch)
        if cell_sig(g, cg) != cell_sig(h, ch):
            return False
        i = next((k for k, c in enumerate(cg) if len(c) > 1), None)
        if i is None:
            pm = {cg[k][0]: ch[k][0] for k in range(len(cg))}
            return all((g[u] >> v & 1) == (h[pm[u]] >> pm[v] & 1) for u in range(n) for v in range(n))
        v = cg[i][0]
        left = cg[:i] + [[v], [x for x in cg[i] if x != v]] + cg[i + 1:]
        for w in ch[i]:
            if rec(left, ch[:i] + [[w], [x for x in ch[i] if x != w]] + ch[i + 1:]):
                return True
        return False

    return rec([list(range(n))], [list(range(n))])


def triangle_free_graphs(N, say=None):
    """All triangle-free graphs on 1..N vertices up to isomorphism, by adding a vertex whose
    neighbourhood is an independent set (every triangle-free graph minus a vertex is triangle-free).
    Returns {n: [adj, ...]}."""
    out = {1: [(0,)]}
    for n in range(2, N + 1):
        buckets = {}
        res = []
        t = time.time()
        for g in out[n - 1]:
            for S in indep_sets(g):
                adj = tuple(g[v] | ((S >> v & 1) << (n - 1)) for v in range(n - 1)) + (S,)
                key = invariant(adj)
                bk = buckets.setdefault(key, [])
                if any(isomorphic(adj, h) for h in bk):
                    continue
                bk.append(adj)
                res.append(adj)
        out[n] = res
        if say:
            say(f"triangle-free graphs on {n} vertices: {len(res)} ({time.time() - t:.1f} s)")
    return out


def is_bipartite(adj):
    n = len(adj)
    col = {}
    for s in range(n):
        if s in col:
            continue
        col[s] = 0
        stack = [s]
        while stack:
            u = stack.pop()
            for v in bits(adj[u]):
                if v not in col:
                    col[v] = 1 - col[u]
                    stack.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def complement(adj):
    n = len(adj)
    full = (1 << n) - 1
    return tuple(full & ~adj[v] & ~(1 << v) for v in range(n))


# ---------------------------------------------------------------- direct exact check

def rule_full(adj, a):
    """The full rule 'maximum cardinality, then largest a-weight' (a generic: ties raise)."""
    G = Graph(adj)
    f = {}
    for X in range(1 << G.n):
        al, M = G.fam(X)
        ws = sorted(((sum(a[u] for u in bits(T)), T) for T in M), reverse=True)
        if len(ws) > 1 and ws[0][0] == ws[1][0]:
            raise RuntimeError("a not generic")
        f[X] = ws[0][1]
    return f


def direct_D(adj, f, w, q):
    """D(q) = 1 - sum w p^2 / c, with p computed over all 2^n retained sets, exactly."""
    n = len(adj)
    q = Fr(q)
    p = [Fr(0)] * n
    for X in range(1 << n):
        pr = q ** popcount(X) * (1 - q) ** (n - popcount(X))
        for v in bits(f[X]):
            p[v] += pr
    c = q / (2 - q)
    return 1 - sum(Fr(w[v]) * p[v] ** 2 for v in range(n)) / c


def series_D(adj, f, w, K):
    n = len(adj)
    B = binom_row(n)
    Nv = [[0] * (K + 1) for _ in range(n)]
    for X, J in f.items():
        s = n - popcount(X)
        if s <= K:
            for v in bits(J):
                Nv[v][s] += 1
    return D_coeffs(w, Nv, n, K, B)


def c5_check(say):
    """39917: C5, a = (100, 11, 102, 30, 40), rank facet x(V) <= 2 (normalized w = 1/2)."""
    adj = [0] * 5
    for i in range(5):
        adj[i] |= 1 << ((i + 1) % 5)
        adj[(i + 1) % 5] |= 1 << i
    a = [100, 11, 102, 30, 40]
    f = rule_full(adj, a)
    w = [Fr(1, 2)] * 5
    D = series_D(adj, f, w, 4)
    eps = Fr(1, 1000)
    Dq = direct_D(adj, f, w, 1 - eps)
    say(f"C5 a={a}: f(V)={sorted(bits(f[31]))}, D coefficients (w = 1/2, normalized) eps^0..4 = {[str(x) for x in D]}")
    say(f"C5 39917 normalization (w = 1, rhs 2): eps^2 coefficient = {2 * D[2]}, "
        f"D/eps^2 at eps = 1/1000: {float(2 * Dq / eps ** 2):.9f}")
    st = test_graph(adj, 3)
    say(f"C5 all rules, K = 3: {json.dumps({k: st[k] for k in ('facets', 'I', 'nodes', 'settled', 'maxorder')})}, "
        f"violations {len(st['violations'])}, undecided {len(st['undecided'])}")
    complete_rule_regression(say)
    return D, Dq, st


def verify_violation(adj, v):
    """Complete a violating partial rule with its cone witness a and recheck it by direct_D at
    q = 1 - 10^-k, k = 1..8 (exact). Returns (q, D) with D < 0, or None."""
    a = [Fr(x) for x in v["a"]]
    n = len(adj)
    for tries in range(20):
        try:
            f = rule_full(adj, a)
            break
        except RuntimeError:  # tie on an undecided set: perturb (decided sets keep strict margins)
            a = [x + Fr(1, 10 ** (6 + tries) * (k + 2)) for k, x in enumerate(a)]
    else:
        return None
    for S, J in v["rule"].items():
        if f[((1 << n) - 1) & ~int(S)] != J:
            raise RuntimeError("completed rule disagrees with the partial rule")
    w = [Fr(x) for x in v["facet"]]
    for k in range(1, 9):
        q = 1 - Fr(1, 10 ** k)
        D = direct_D(adj, f, w, q)
        if D < 0:
            return str(q), str(D)
    return None


def witness_910(say):
    """Attack C's worst values at q = 9/10 for n = 7 and n = 8 (search/NOTES.md Results) on the graphs named
    there: the worst rule cmax_search.py finds at q = 9/10, its exact clique value (cmax_search.exact_violation,
    Fractions) and its facet. Both are clique facets (proved for every rule, ../NOTES.md §5)."""
    sys.path.insert(0, HERE)
    import cmax_search as C
    q = Fr(9, 10)
    for adj, value in (((80, 40, 104, 70, 97, 22, 29), Fr(49999228939539, 50000000000000)),
                       ((48, 48, 200, 196, 131, 67, 172, 92), Fr(4999999228939539, 5000000000000000))):
        worst, _ = C.search_graph(adj, [q])
        val, d = worst[q]
        _, r = C.exact_violation(adj, len(adj), d["cnt"], d["w"], q)
        w = [Fr(x) for x in d["w"]]
        K = [v for v in range(len(adj)) if w[v] != 0]
        cl = is_clique_facet(adj, w)
        assert r == value and cl and all(w[v] == 1 for v in K), (adj, r, w)
        say(f"n{len(adj)} {list(adj)} q = 9/10: cmax_search worst float {val:.16f}, exact clique value {r} = "
            f"{float(r):.16f} (1 - value = {float(1 - r):.10e}) on facet {[str(x) for x in w]}, the "
            f"{len(K)}-clique {K} (clique facet, proved for every rule)")
    for adj in ((80, 40, 104, 70, 97, 22, 29),):
        n = len(adj)
        quads = [list(bits(S)) for S in range(1 << n) if popcount(S) == 4]
        assert not any(all(adj[u] >> v & 1 for u in K for v in K if u != v) for K in quads)
        say(f"n{n} {list(adj)} has clique number 3 (no 4-clique), so its q = 9/10 worst value is on a triangle")


def compare_n8(say, samples):
    """The near-1 records of results/exact_recheck_n8.jsonl at q = 1 - 10^-3, exactly:
    (a) the worst rule cmax_search.py finds at q = 999/1000 (float search, pruning tolerance 1e-9, so at
        this q it is a genuine maximum rule with a large clique value, not certified the worst one):
        its exact D, its series through eps^6 evaluated at eps = 10^-3, the leading order, and whether
        its facet is a clique facet (those are proved for every rule and excluded from the test);
    (b) `samples` random generic a per graph (rules built from the definition): for every facet tight at
        f(V), D at q = 999/1000 exactly is positive, its leading order is <= near1's maximum order for the
        graph, and the order-6 series matches the exact D to within 10^-18."""
    import random
    sys.path.insert(0, HERE)
    import cmax_search as C
    eps = Fr(1, 1000)
    q = 1 - eps
    rng = random.Random(530)
    recs = [json.loads(line) for line in open(os.path.join(HERE, "results", "exact_recheck_n8.jsonl"))]
    for rec in recs:
        adj = tuple(rec["adj"])
        n = len(adj)
        st = test_graph(adj, 3)
        t = time.process_time()
        worst, _ = C.search_graph(adj, [q])
        val, d = worst[q]
        _, r = C.exact_violation(adj, n, d["cnt"], d["w"], q)
        w = [Fr(x) for x in d["w"]]
        Nv = [[d["cnt"][v][n - s] for s in range(7)] for v in range(n)]
        ser = D_coeffs(w, Nv, n, 6, binom_row(n))
        lead = next((k for k, x in enumerate(ser) if x != 0), None)
        approx = sum(x * eps ** k for k, x in enumerate(ser))
        cl = is_clique_facet(adj, w)
        assert cl or lead <= st["maxorder"]
        say(f"n8 {list(adj)}: near1 K=3 maxorder {st['maxorder']} settled {st['settled']} violations {len(st['violations'])}; "
            f"cmax_search worst at 999/1000: float {val:.12f}, exact 1 - D = {float(r):.15f}, D = {float(1 - r):.6e}, "
            f"facet {[str(x) for x in w]} ({'clique facet, proved for every rule' if cl else 'nonclique facet'}); "
            f"series of that rule {[str(x) for x in ser]} (lead order {lead}), sum at eps = 1e-3: {float(approx):.6e}, "
            f"|exact - series| = {float(abs(1 - r - approx)):.2e} ({time.process_time() - t:.1f} s)")
        assert 1 - r > 0 and abs(1 - r - approx) < Fr(1, 10 ** 18)
        G = Graph(adj)
        facets = [x for x in stab_facets(adj, G.isets) if not is_clique_facet(adj, x)]
        orders = {}
        for _ in range(samples):
            a = [rng.randrange(1, 10 ** 6) for _ in range(n)]
            try:
                f = rule_full(adj, a)
            except RuntimeError:
                continue
            for x in facets:
                if sum(x[u] for u in bits(f[(1 << n) - 1])) != 1:
                    continue
                Nv = [[0] * 7 for _ in range(n)]
                for X, J in f.items():
                    s = n - popcount(X)
                    if s <= 6:
                        for v in bits(J):
                            Nv[v][s] += 1
                ser = D_coeffs(x, Nv, n, 6, binom_row(n))
                Dq = direct_D(adj, f, x, q)
                lead = next(k for k, y in enumerate(ser) if y != 0)
                assert Dq > 0 and ser[lead] > 0 and lead <= st["maxorder"], (a, x, ser)
                assert abs(Dq - sum(y * eps ** k for k, y in enumerate(ser))) < Fr(1, 10 ** 18)
                orders[lead] = orders.get(lead, 0) + 1
        say(f"   {samples} random rules: tight (rule, facet) pairs by leading order {dict(sorted(orders.items()))}, "
            f"all D(999/1000) > 0 and series = exact to 1e-18")


def test_graph_all(adj, facets=None):
    """Mode 'all': every deterministic maximum rule (f(X) any member of M(X), no realisability by a and no
    heredity), to order 4. This decides the same question as mode 'greedy': at each q the p of any maximum
    rule (randomized too) lies in the polytope whose vertices are the generic-a rules, and D is concave in
    p, so D > 0 near q = 1 for every generic-a rule gives it for every rule; conversely a deterministic rule
    with a negative leading coefficient is itself a counterexample (it is a maximum rule).
    Without the cone the sets S are independent, and per (I, facet):
      layer 1: D_1 = Base_1 - 2 sum_{|S|=1} w(I cap f(V-S)) >= 0; if its minimum is 0, enumerate the
               argmax choices on the singletons (distinct count vectors N(1) on supp w only);
      layer 2: min D_2 = Base_2(N(1)) - 2 sum_{|S|=2} max_T w(I cap T)  (separable);
      layer 3: D_3 is affine in N(2) (P^(2) pairs only with P^(0), P^(1) in [p^2]_{<=3}), so
               min D_3 = beta + sum_{|S|=2} min_{T in argmax_S} gamma(T) - 2 sum_{|S|=3} max_T w(I cap T)
               over the rules with D_1 = D_2 = 0 (separable). beta, gamma are read off D_coeffs and the
               minimum is rechecked by D_coeffs on one minimizing rule.
      layer 4: see order4 below, used only where min D_3 = 0.
    Returns stats like test_graph; 'U' = some rule has D_1 = ... = D_4 = 0 (or the order-4 sumset cap)."""
    G = Graph(adj)
    n = G.n
    if facets is None:
        facets = stab_facets(adj, G.isets)
    nclique = sum(1 for w in facets if is_clique_facet(adj, w))
    facets = [w for w in facets if not is_clique_facet(adj, w)]
    B = binom_row(n)
    full = G.full
    alpha, MV = G.fam(full)
    layers = {j: [S for S in range(1, 1 << n) if popcount(S) == j] for j in (1, 2, 3, 4)}
    fams = {S: G.fam(full & ~S)[1] for j in (1, 2, 3, 4) for S in layers[j]}
    stats = {"facets": len(facets), "clique_facets": nclique, "I": 0, "nodes": 0, "settled": {}, "undecided": [],
             "violations": [], "maxorder": 0}
    for I in MV:
        live = [w for w in facets if sum(w[u] for u in bits(I)) == 1]
        if live:
            stats["I"] += 1
        for w in live:
            sup = [v for v in range(n) if w[v] != 0]

            def wI(T):
                return sum(w[u] for u in bits(I & T))

            def coeff(N, j):
                return D_coeffs(w, N, n, j, B)[j]

            def empty():
                N = [[0] * 5 for _ in range(n)]
                for v in bits(I):
                    N[v][0] = 1
                return N

            mx = {S: max(wI(T) for T in fams[S]) for j in (1, 2, 3, 4) for S in layers[j]}
            arg = {S: [T for T in fams[S] if wI(T) == mx[S]] for j in (1, 2, 3) for S in layers[j]}
            def order4(N, gam, rule):
                """Rules with D_1 = D_2 = D_3 = 0 in this layer-1 branch: layer 2 in argmin gamma within the
                argmax sets, layer 3 in the argmax sets. D_4 is affine in N(3) with slope gamma4 depending on
                N(0), N(1) only (P^(3) pairs with P^(0), P^(1) in [p^2]_{<=4}) and concave in N(2) (the
                -w_v N_v(2)^2 term), so its minimum is taken over the reachable N(2) vectors (exact sumset DP,
                capped) and the separable layer-3/4 minima. Returns (sign or 'U', a minimizing rule, min D_4)."""
                A2 = {S: [T for T in arg[S] if sum(gam.get(v, 0) for v in bits(T)) ==
                          min(sum(gam.get(v, 0) for v in bits(U)) for U in arg[S])] for S in layers[2]}
                N0 = [row[:] for row in N]
                for v in range(n):
                    N0[v][2] = N0[v][3] = N0[v][4] = 0
                b0 = coeff(N0, 4)
                g4 = {}
                for v in sup:
                    N0[v][3] += 1
                    g4[v] = coeff(N0, 4) - b0
                    N0[v][3] -= 1
                pick3 = {S: min(arg[S], key=lambda T: sum(g4.get(v, 0) for v in bits(T))) for S in layers[3]}
                c3 = sum(sum(g4.get(v, 0) for v in bits(T)) for T in pick3.values()) - 2 * sum(mx[S] for S in layers[4])
                reach = {tuple(0 for _ in sup): None}
                back = []
                for S in layers[2]:
                    nxt = {}
                    for r in reach:
                        for T in A2[S]:
                            r2 = tuple(x + (T >> v & 1) for x, v in zip(r, sup))
                            if r2 not in nxt:
                                nxt[r2] = (r, T)
                    back.append((S, nxt))
                    reach = nxt
                    if len(reach) > 200000:
                        return "U", rule, None
                best = None
                for r in reach:
                    for v, x in zip(sup, r):
                        N0[v][2] = x
                    d = coeff(N0, 4) + c3
                    if best is None or d < best[0]:
                        best = (d, r)
                d4, r = best
                rule4 = dict(rule)
                for S, mp in reversed(back):
                    r, T = mp[r]
                    rule4[S] = T
                rule4.update(pick3)
                rule4.update({S: next(T for T in fams[S] if wI(T) == mx[S]) for S in layers[4]})
                N2 = empty()
                for S, T in rule4.items():
                    for v in bits(T):
                        N2[v][popcount(S)] += 1
                full4 = D_coeffs(w, N2, n, 4, B)
                assert full4[1] == 0 and full4[2] == 0 and full4[3] == 0 and full4[4] == d4, "order-4 minimum failed"
                return (1 if d4 > 0 else -1 if d4 < 0 else "U"), rule4, d4

            m1 = coeff(empty(), 1) - 2 * sum(mx[S] for S in layers[1])
            assert m1 >= 0, "D_1 < 0 is impossible"
            order = 1
            if m1 == 0:
                seen = set()
                for combo in itertools.product(*(arg[S] for S in layers[1])):
                    N = empty()
                    for T in combo:
                        for v in bits(T):
                            N[v][1] += 1
                    key = tuple(N[v][1] for v in sup)
                    if key in seen:
                        continue
                    seen.add(key)
                    stats["nodes"] += 1
                    rule = dict(zip(layers[1], combo))
                    m2 = coeff(N, 2) - 2 * sum(mx[S] for S in layers[2])
                    if m2 < 0:
                        rule.update({S: arg[S][0] for S in layers[2]})
                        stats["violations"].append({"I": I, "facet": [str(x) for x in w], "order": 2, "Dj": str(m2),
                                                    "rule": {str(S): T for S, T in rule.items()}})
                        order = max(order, 2)
                        continue
                    if m2 > 0:
                        order = max(order, 2)
                        continue
                    beta = coeff(N, 3)
                    gam = {}
                    for v in sup:
                        N[v][2] += 1
                        gam[v] = coeff(N, 3) - beta
                        N[v][2] -= 1
                    pick = {S: min(arg[S], key=lambda T: sum(gam.get(v, 0) for v in bits(T))) for S in layers[2]}
                    m3 = beta + sum(sum(gam.get(v, 0) for v in bits(T)) for T in pick.values()) \
                        - 2 * sum(mx[S] for S in layers[3])
                    # recheck on one minimizing rule with the full counts
                    rule.update(pick)
                    rule.update({S: next(T for T in fams[S] if wI(T) == mx[S]) for S in layers[3]})
                    N2 = empty()
                    for S, T in rule.items():
                        for v in bits(T):
                            N2[v][popcount(S)] += 1
                    full3 = D_coeffs(w, N2, n, 3, B)
                    assert full3[1] == 0 and full3[2] == 0 and full3[3] == m3, "affine layer-3 minimum failed"
                    if m3 < 0:
                        stats["violations"].append({"I": I, "facet": [str(x) for x in w], "order": 3, "Dj": str(m3),
                                                    "rule": {str(S): T for S, T in rule.items()}})
                        order = max(order, 3)
                    elif m3 > 0:
                        order = max(order, 3)
                    else:
                        o4, rule4, d4 = order4(N, gam, rule)
                        if o4 == "U":
                            order = "U"
                            stats["undecided"].append({"I": I, "facet": [str(x) for x in w], "K": 4, "D4": str(d4),
                                                       "rule": {str(S): T for S, T in rule4.items()}})
                            break
                        if o4 < 0:
                            stats["violations"].append({"I": I, "facet": [str(x) for x in w], "order": 4, "Dj": str(d4),
                                                        "rule": {str(S): T for S, T in rule4.items()}})
                        order = max(order, 4)
            stats["settled"][str(order)] = stats["settled"].get(str(order), 0) + 1
            if order != "U":
                stats["maxorder"] = max(stats["maxorder"], order)
    return stats


def complete_rule(adj, v):
    """Mode 'all': the full deterministic rule of a record v. v["rule"] maps the deleted set S (|S| >= 1) to
    f(V - S) and v["I"] is f(V); every other set gets the first member of its maximum family."""
    G = Graph(adj)
    part = {G.full & ~int(S): T for S, T in v["rule"].items()}
    part[G.full] = v["I"]
    return {X: part.get(X, G.fam(X)[1][0]) for X in range(1 << G.n)}


def complete_rule_regression(say):
    """complete_rule keeps a recorded f(V) that is not the first maximum set (north-wren, t-7bc29bae07
    review): on C5, for each generic a below, the record of rule_full(a) through |S| <= 2 is completed and
    its series through eps^2 must equal the original rule's."""
    adj = [0] * 5
    for i in range(5):
        adj[i] |= 1 << ((i + 1) % 5)
        adj[(i + 1) % 5] |= 1 << i
    G = Graph(adj)
    w = [Fr(1, 2)] * 5
    first = G.fam(G.full)[1][0]
    seen = set()
    for a in ([100, 11, 102, 30, 40], [40, 100, 11, 102, 30], [30, 40, 100, 11, 102], [102, 30, 40, 100, 11],
              [11, 102, 30, 40, 100]):
        f = rule_full(adj, a)
        I = f[G.full]
        v = {"I": I, "facet": [str(x) for x in w],
             "rule": {str(S): f[G.full & ~S] for S in range(1, 32) if popcount(S) <= 2}}
        g = complete_rule(adj, v)
        s_f, s_g = series_D(adj, f, w, 2), series_D(adj, g, w, 2)
        assert g[G.full] == I and s_f == s_g, (a, I, g[G.full], s_f, s_g)
        seen.add(I)
        say(f"complete_rule regression C5 a={a}: f(V)={sorted(bits(I))}{' (not the first maximum set)' if I != first else ''}, "
            f"series through eps^2 {[str(x) for x in s_f]} kept")
    assert len(seen) == 5 and any(I != first for I in seen)


def verify_rule_violation(adj, v):
    """Mode 'all': complete the partial deterministic rule (sets V - S, |S| <= 4) by the first maximum
    subset elsewhere and recheck by direct_D at q = 1 - 10^-k, k = 1..8."""
    f = complete_rule(adj, v)
    w = [Fr(x) for x in v["facet"]]
    for k in range(1, 9):
        q = 1 - Fr(1, 10 ** k)
        D = direct_D(adj, f, w, q)
        if D < 0:
            return str(q), str(D)
    return None


def run_one(job):
    """Test one graph at K, K + 1, ..., Kmax until no cell is undecided (mode 'greedy'), or by
    test_graph_all to order 3 (mode 'all'). Returns a JSON record."""
    adj, K, Kmax = job[:3]
    mode = job[3] if len(job) > 3 else "greedy"
    t = time.process_time()
    if mode == "all":
        st = test_graph_all(adj)
        K = 4 if any(int(k) == 4 for k in st["settled"] if k != "U") or st["undecided"] else 3
        for v in st["violations"]:
            v["direct"] = verify_rule_violation(adj, v)
        return {"adj": list(adj), "n": len(adj), "mode": mode, "K": K, "facets": st["facets"],
                "clique_facets": st["clique_facets"], "I": st["I"], "nodes": st["nodes"], "settled": st["settled"],
                "maxorder": st["maxorder"], "undecided": st["undecided"], "violations": st["violations"],
                "cpu": round(time.process_time() - t, 3)}
    while True:
        st = test_graph(adj, K)
        if not st["undecided"] or K >= Kmax:
            break
        K += 1
    for v in st["violations"]:
        v["direct"] = verify_violation(adj, v)
    return {"adj": list(adj), "n": len(adj), "K": K, "facets": st["facets"], "clique_facets": st["clique_facets"],
            "I": st["I"], "nodes": st["nodes"], "settled": st["settled"], "maxorder": st["maxorder"],
            "undecided": st["undecided"], "violations": st["violations"], "cpu": round(time.process_time() - t, 3)}


def run_batch(label, graphs, args, say):
    """Run every graph (multiprocessing, args.jobs), write JSONL records, print a summary."""
    import multiprocessing as mp
    out, old = None, []
    if args.out:
        path = os.path.join(args.out, f"near1_{label}.jsonl")
        if args.resume and os.path.exists(path):
            with open(path) as fh:
                text = fh.read()
            keep = text if text.endswith("\n") else text[:text.rfind("\n") + 1]  # drop a line cut off by a kill
            if keep != text:
                with open(path, "w") as fh:
                    fh.write(keep)
            old = [json.loads(line) for line in keep.splitlines() if line.strip()]
            say(f"  {label}: resuming, {len(old)} records already in {path}")
        os.makedirs(args.out, exist_ok=True)
        out = open(path, "a" if args.resume else "w")
    t0 = time.time()
    agg = {"graphs": 0, "cpu": 0.0, "maxorder": {}, "settled": {}, "undecided_graphs": 0, "violations": 0, "K": {},
           "facets": 0, "no_live": 0, "maxcpu": 0.0}
    done = {tuple(r["adj"]) for r in old}
    jobs = [(tuple(g), args.K, args.Kmax, args.mode) for g in graphs if tuple(g) not in done]

    def results():
        yield from old
        with mp.Pool(args.jobs) as pool:
            for r in pool.imap(run_one, jobs, chunksize=4):
                yield r

    for r in results():
        if True:
            agg["graphs"] += 1
            agg["cpu"] += r["cpu"]
            agg["maxcpu"] = max(agg["maxcpu"], r["cpu"])
            agg["facets"] += r["facets"]
            if not r["settled"] and not r["undecided"]:
                agg["no_live"] += 1  # no nonclique facet is tight at any maximum independent set
            mo = str(r["maxorder"])
            agg["maxorder"][mo] = agg["maxorder"].get(mo, 0) + 1
            for k, c in r["settled"].items():
                agg["settled"][k] = agg["settled"].get(k, 0) + c
            agg["K"][str(r["K"])] = agg["K"].get(str(r["K"]), 0) + 1
            if r["undecided"]:
                agg["undecided_graphs"] += 1
                say(f"UNDECIDED at K = {r['K']}: {r['adj']} cells {len(r['undecided'])}")
            if r["violations"]:
                agg["violations"] += len(r["violations"])
                for v in r["violations"]:
                    say(f"VIOLATION {label}: adj {r['adj']} I {v['I']} facet {v['facet']} order {v['order']} "
                        f"D_order {v['Dj']} a {v.get('a')} direct {v['direct']}")
            if out and tuple(r["adj"]) not in done:
                out.write(json.dumps(r) + "\n")
                out.flush()
            if agg["graphs"] % 500 == 0:
                say(f"  {label}: {agg['graphs']}/{len(graphs)} done, {time.time() - t0:.0f} s")
    say(f"{label}: {agg['graphs']} graphs, wall {time.time() - t0:.1f} s, cpu {agg['cpu']:.1f} s (max {agg['maxcpu']:.2f} s "
        f"per graph), {agg['facets']} nonclique facets; graphs by max leading order {dict(sorted(agg['maxorder'].items()))} "
        f"(0 = no nonclique facet tight at any maximum independent set: {agg['no_live']}); "
        f"(I, facet) pairs by max leading order over rules {dict(sorted(agg['settled'].items()))}; final K {agg['K']}; "
        f"graphs with undecided cells {agg['undecided_graphs']}; VIOLATIONS {agg['violations']}")
    return agg


def searched_graphs(n):
    out = []
    with open(os.path.join(HERE, "results", f"results_n{n}.jsonl")) as fh:
        for line in fh:
            r = json.loads(line)
            if "skip" not in r:
                out.append(tuple(r["adj"]))
    # summarize.py deduplicates resumed runs by graph; do the same
    return sorted(set(out))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--c5", action="store_true", help="reproduce the C5 value of 39917")
    ap.add_argument("--adj", type=str, help="comma-separated adjacency bitmasks of one graph")
    ap.add_argument("--compare-n8", type=int, default=0, metavar="SAMPLES",
                    help="exact comparison at q = 1 - 10^-3 on results/exact_recheck_n8.jsonl (SAMPLES random rules each)")
    ap.add_argument("--witness-910", action="store_true",
                    help="attack C's q = 9/10 worst values for n = 7, 8 and their (clique) facets, exactly")
    ap.add_argument("--searched", type=int, nargs="*", default=[],
                    help="run every searched graph of results/results_n<N>.jsonl")
    ap.add_argument("--alpha2", type=int, nargs="*", default=[],
                    help="run every imperfect alpha = 2 graph on N vertices (complements of non-bipartite triangle-free graphs)")
    ap.add_argument("--cache", type=str, help="directory caching the triangle-free graphs (JSON per n)")
    ap.add_argument("--out", type=str, help="directory for near1_<label>.jsonl records")
    ap.add_argument("-K", type=int, default=3, help="first order tried")
    ap.add_argument("--Kmax", type=int, default=6, help="raise K up to this while cells are undecided")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--resume", action="store_true", help="keep the records already in --out and run only the rest "
                    "(the summary counts all records, the run times only the new ones)")
    ap.add_argument("--mode", choices=["greedy", "all"], default="greedy",
                    help="greedy: generic-a rules by the layered DFS with the exact cone (-K, --Kmax); "
                         "all: every deterministic maximum rule, order 3, separable minimum per layer")
    args = ap.parse_args()

    def say(*a):
        print(*a, flush=True)

    if args.c5:
        c5_check(say)
    if args.witness_910:
        witness_910(say)
    if args.compare_n8:
        compare_n8(say, args.compare_n8)
    if args.adj:
        adj = [int(x) for x in args.adj.split(",")]
        r = run_one((tuple(adj), args.K, args.Kmax, args.mode))
        say(json.dumps(r))
    for n in args.searched:
        gs = searched_graphs(n)
        say(f"searched n = {n}: {len(gs)} graphs (results/results_n{n}.jsonl, records without 'skip')")
        run_batch(f"searched_n{n}" + ("_all" if args.mode == "all" else ""), gs, args, say)
    if args.alpha2:
        N = max(args.alpha2)
        tf = triangle_free_cached(N, args.cache, say)
        for n in sorted(args.alpha2):
            nb = [g for g in tf[n] if not is_bipartite(g)]
            say(f"n = {n}: {len(tf[n])} triangle-free graphs, {len(tf[n]) - len(nb)} bipartite, {len(nb)} non-bipartite "
                f"(OEIS A006785, A033995); complements = the imperfect alpha = 2 graphs")
            run_batch(f"alpha2_n{n}" + ("_all" if args.mode == "all" else ""), [complement(g) for g in nb], args, say)


def triangle_free_cached(N, cache, say):
    if cache:
        path = os.path.join(cache, f"trianglefree_upto{N}.json")
        if os.path.exists(path):
            with open(path) as fh:
                d = json.load(fh)
            tf = {int(k): [tuple(g) for g in v] for k, v in d.items()}
            for n in range(1, N + 1):
                say(f"triangle-free graphs on {n} vertices: {len(tf[n])} (cache {path})")
            return tf
    tf = triangle_free_graphs(N, say)
    if cache:
        os.makedirs(cache, exist_ok=True)
        with open(path, "w") as fh:
            json.dump({str(k): [list(g) for g in v] for k, v in tf.items()}, fh)
    return tf


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are asserts")
    main()
