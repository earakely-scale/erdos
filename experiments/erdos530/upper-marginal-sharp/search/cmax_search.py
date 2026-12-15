#!/usr/bin/env python3
"""Exhaustive search for counterexamples to (C_max) on small graphs (Erdős #530, t-082a71beaf).

For a graph G, retention q and a maximum rule f (f(X) is a maximum independent subset of the
retained set X, any tie-break), p_v = P(v in f(X)). The clique value at q is
    ratio(f, q) = max { sum_v w_v p_v^2 / c : w >= 0, w(I) <= 1 for every maximal independent I },
with c = q/(2-q); (C_max) at q says ratio <= 1 for every maximum rule (../NOTES.md §0, §9).

Which rules. ratio(., q) is a convex, coordinatewise nondecreasing function of p, so its maximum
over the marginal polytope P*_max of maximum rules is attained at a vertex that maximizes a
strictly positive direction a. Such a vertex is the rule "among the maximum independent subsets
of X take the one of largest a-weight" for a generic a > 0. These rules depend on X only through
the family M(X) of maximum independent subsets, so the search is a DFS over the distinct families
with |M| >= 2, choosing the argmax and keeping the strict inequalities a(S) >= a(T) + 1 with
a >= 1 (as in ../cmax/enum_rules.py, there for maximal sets). Feasibility is by LP (HiGHS).

Three reductions keep this exact but fast (see Search and search_graph):
1. Supports. The maximum over w is attained at a vertex of W = {w >= 0 : w(I) <= 1}, i.e. a
   normalized nontrivial facet of STAB(G) (qhull, checked exactly). For w supported in U only the
   projection of P*_max to U matters, so the DFS runs in |U| dimensions over the restricted families
   {S cap U}, once per inclusion-maximal facet support U. Each leaf is completed to a genuine rule.
2. Branch and bound (exact up to 1e-9). With f the fixed part of p and u the union part of the
   unfixed families, sum w p^2 <= sum w f^2 + sum_R mass_R max_{S in R} sum_{v in S} w_v (2 f_v + u_v);
   a child whose bound is at most the incumbent at every q (+1e-9) is skipped before its LP.
3. Infeasibility certificates. A branch is infeasible without an LP when one old difference row,
   or the sum of two, is componentwise <= the negated new row (Farkas: a(T) > a(S) on the cone).

Which graphs. Connected graphs only: P*_max and the clique-value set both split as products over
components. Perfect graphs and the class of ../cmax/NOTES.md Corollary 3 (clique-sums of perfect
graphs, C5 and C7) are proved for every rule at every retention, so they are skipped: a graph is
skipped if every atom of its clique-cutset decomposition is perfect or an induced C5/C7.

Output: one JSON line per graph in <out>/results_n<N>.jsonl (resume skips graphs already there),
progress in <out>/progress.log.
"""
import argparse, glob, json, os, sys, time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import graphs as Gr


def indep_sets(adj):
    n = len(adj)
    return [m for m in range(1 << n) if all(not (m >> u & 1 and adj[u] & m) for u in range(n))]


def popcount(x):
    return bin(x).count("1")


def skip_reason(adj):
    if not Gr.has_odd_hole_or_antihole(adj):
        return "perfect"
    ats = Gr.atoms(adj)
    if len(ats) > 1:
        ok = True
        for a in ats:
            h = Gr.induced(adj, a)
            if Gr.has_odd_hole_or_antihole(h) and not (len(h) in (5, 7) and Gr.is_induced_cycle(h, range(len(h)))):
                ok = False
        if ok:
            return "clique-sum of perfect/C5/C7"
    if len(adj) in (5, 7) and Gr.is_induced_cycle(adj, range(len(adj))):
        return "C5/C7 (cmax/NOTES.md Theorem 2)"
    return None


def stab_facets(adj, I):
    """Vertices w != 0 of W = {w >= 0 : w(I) <= 1 for every independent I}: the normalized nontrivial
    facets a.x <= b of STAB(G) (antiblocking duality), from qhull on the independent-set vectors,
    rationalized and checked exactly (w >= 0 and max_I w(I) = 1)."""
    from scipy.spatial import ConvexHull
    n = len(adj)
    pts = np.array([[(S >> u) & 1 for u in range(n)] for S in I], dtype=float)
    hull = ConvexHull(pts)
    out = {}
    for eq in hull.equations:
        nrm, off = eq[:-1], eq[-1]
        if off > -1e-9 or nrm.min() < -1e-9:
            continue  # nonnegativity facet x_v >= 0
        w = tuple(max(Fr(float(t / -off)).limit_denominator(1000), Fr(0)) for t in nrm)
        top = max(sum(w[u] for u in range(n) if S >> u & 1) for S in I)
        if top != 1:
            raise RuntimeError(f"facet rationalization failed: {w} max {top}")
        out[w] = True
    return list(out)


def automorphisms(adj):
    """All automorphisms of the graph (backtracking; fine for n <= 10)."""
    n = len(adj)
    deg = [popcount(x) for x in adj]
    out = []
    p = [-1] * n
    used = [False] * n

    def bt(v):
        if v == n:
            out.append(tuple(p))
            return
        for u in range(n):
            if used[u] or deg[u] != deg[v]:
                continue
            if all((adj[v] >> w & 1) == (adj[u] >> p[w] & 1) for w in range(v)):
                p[v] = u
                used[u] = True
                bt(v + 1)
                used[u] = False
        p[v] = -1

    bt(0)
    return out


def symmetry_rows(adj):
    """Rows r (meaning r.a <= -1) of a stabilizer-chain fundamental domain of Aut(G) acting on a:
    a_{v_i} > a_u for every u != v_i in the orbit of v_i under the pointwise stabilizer of v_0..v_{i-1}.
    Every generic a has an image a o sigma (sigma in Aut(G)) in this domain (take sigma(v_0) the argmax of
    a on the orbit of v_0, then recurse in the stabilizer), the rule of a o sigma is sigma^{-1} applied to the
    rule of a on sigma X, so its marginals are p o sigma, and the facet set of STAB(G) is Aut-invariant:
    the clique value over all facets (support U = V) is unchanged. Margin 1 is a scaling of the open cone."""
    n = len(adj)
    H = automorphisms(adj)
    rows = []
    for v in range(n):
        if len(H) <= 1:
            break
        orb = sorted(set(h[v] for h in H))
        for u in orb:
            if u != v:
                r = np.zeros(n)
                r[u] += 1
                r[v] -= 1
                rows.append(r)
        H = [h for h in H if h[v] == v]
    return rows


class Search:
    """Rules restricted to a support U (bitmask). For w supported in U, sum_v w_v p_v^2 depends on p
    only through p_U, and its maximum over P*_max is attained at a vertex of the projection p_U(P*_max)
    that maximizes a direction a > 0 on U (the function is convex and nondecreasing in p_U). Such a
    vertex is the rule "maximum cardinality, then largest a(S cap U)", which depends on X only through
    the restricted family {S cap U : S in M(X)} with sets that are proper subsets of others removed
    (a > 0). The DFS runs over these restricted families in |U| dimensions. Each leaf is completed to
    a genuine maximum rule (any S with the chosen S cap U) and evaluated against every vertex of W."""

    def __init__(self, adj, qs, U=None, I=None, fams=None, W=None, inc=None, order="mass", only=None,
                 floor=None, deadline=None, sym=None):
        self.adj = adj
        self.sym = sym or []  # initial rows (symmetry_rows), only for U = V
        # floor[q]: prune against max(incumbent, floor) (certify mode, see search_graph); deadline: CPU time
        # (process_time) after which run() raises Budget.
        self.floor = floor if floor is not None else {q: -1.0 for q in qs}
        self.deadline = deadline
        n = self.n = len(adj)
        self.U = (1 << n) - 1 if U is None else U
        self.Uidx = [u for u in range(n) if self.U >> u & 1]
        self.I = I if I is not None else indep_sets(adj)
        if fams is None:
            fams = {}
            for X in range(1 << n):
                c = [S for S in self.I if not S & ~X]
                a = max(popcount(S) for S in c)
                M = tuple(sorted(S for S in c if popcount(S) == a))
                fams.setdefault(M, []).append(X)
        self.fams = list(fams.items())
        self.W = W if W is not None else stab_facets(adj, self.I)
        self.Wm = np.array([[float(t) for t in w] for w in self.W])
        # histogram of |X| per family, and the restricted families
        self.H = np.zeros((len(self.fams), n + 1))
        self.key = []
        for i, (M, Xs) in enumerate(self.fams):
            for X in Xs:
                self.H[i, popcount(X)] += 1
            R = sorted(set(S & self.U for S in M))
            R = tuple(A for A in R if not any(B != A and B & A == A for B in R))
            self.key.append(R)
        self.qs = qs
        self.basis = {q: np.array([float(q) ** k * (1 - float(q)) ** (n - k) for k in range(n + 1)]) for q in qs}
        # Branch and bound. mass[R][q] = P_q(the restricted family is R); the marginal of v in U is at most
        # (chosen part of the fixed families) + sum over the unfixed R of mass * [v in union of R], and
        # sum_v w_v p_v^2 is nondecreasing in p, so the subtree's clique value (over the w supported in U)
        # is at most max_{w in W_U} sum w hi^2 / c. A q is dropped below a node when this bound is at most
        # the incumbent for q; the node is pruned when no q is left.
        qv = np.array([float(q) for q in qs])
        Pm = self.H @ np.array([[float(q) ** k * (1 - float(q)) ** (n - k) for q in qs] for k in range(n + 1)])
        mass = {}
        for i, R in enumerate(self.key):
            mass[R] = mass.get(R, 0) + Pm[i]
        keys = set(R for R in self.key if len(R) > 1)
        if order == "mass":
            self.branch = sorted(keys, key=lambda R: (-float(mass[R][len(qs) // 2]), R))
        else:
            self.branch = sorted(keys, key=lambda R: (len(R), R))
        d = len(self.Uidx)
        self.ind = {}
        for R in mass:
            for S in R:
                self.ind[S] = self.vec(S)
        self.mass = mass
        base = np.zeros((len(qs), d))
        for R in mass:
            if len(R) == 1:
                base += np.outer(mass[R], self.ind[R[0]])
        self.base = base
        suf = [np.zeros((len(qs), d))]
        for R in reversed(self.branch):
            un = np.zeros(d)
            for S in R:
                un = np.maximum(un, self.ind[S])
            suf.append(suf[-1] + np.outer(mass[R], un))
        self.suf = suf[::-1]
        WU = [j for j, w in enumerate(self.W) if not any(w[u] > 0 for u in range(n) if not self.U >> u & 1)]
        if only is not None:  # bound with the facets in `only` alone (per-facet search, see search_graph)
            WU = [j for j in WU if j in only]
        self.WUm = np.array([[float(self.W[j][u]) for u in self.Uidx] for j in WU]) if WU else np.zeros((0, d))
        self.scale = (2 - qv) / qv
        self.inc = inc if inc is not None else {q: -1.0 for q in qs}
        self.npruned = 0
        self.ncert = 0
        self.npool = 0
        self.pool = []
        self.nnew = 0
        # Sharper separable bound. With f the fixed part, s_v = sum over unfixed R of mass_R [v in S_R] and
        # u_v >= s_v the union part, p_v^2 = f_v^2 + 2 f_v s_v + s_v^2 <= f_v^2 + (2 f_v + u_v) s_v, so
        # sum w p^2 <= sum w f^2 + sum_R mass_R max_{S in R} sum_{v in S} w_v (2 f_v + u_v).
        self.Sall = np.array([self.ind[S] for R in self.branch for S in R]).reshape(-1, d)
        starts, pos = [], 0
        for R in self.branch:
            starts.append(pos)
            pos += len(R)
        self.starts = np.array(starts, dtype=int)
        self.fmass = np.array([self.mass[R] for R in self.branch]).reshape(-1, len(qs))  # (nfam, nq)
        self.rng = np.random.default_rng(530)
        self.nlp = 0
        self.nleaf = 0
        self.worst = {q: (-1.0, None) for q in qs}

    def vec(self, S):
        return np.array([(S >> u) & 1 for u in self.Uidx], dtype=float)

    def feasible(self, rows):
        """A point with every difference >= 1 and a >= 1, or None. Rows r mean r.a <= -1, i.e.
        P.a >= 1 with P = -r. Before the LP: (i) if a nonnegative combination of at most two old rows
        is <= the negated new row componentwise, then the new difference is negative for every a > 0
        in the cone (Farkas), so the branch is infeasible; (ii) a pool point with all differences > 0
        is scaled to margin >= 1. Otherwise the LP is solved with margin 2 and the vertex is moved by a
        random vector in [0, 1/(2d)]^d, which keeps margin >= 1.5 and makes the point generic."""
        d = len(self.Uidx)
        A = np.array(rows)
        P = -A
        if len(rows) > 1:
            old, new = P[:-self.nnew], P[-self.nnew:]
            for t in new:
                if np.all(old <= -t[None, :], axis=1).any():
                    self.ncert += 1
                    return None
                if len(old) <= 120:
                    S2 = old[:, None, :] + old[None, :, :]
                    if np.all(S2 <= -t[None, None, :], axis=2).any():
                        self.ncert += 1
                        return None
        if self.pool:
            Q = np.array(self.pool)
            m = (Q @ P.T).min(axis=1)
            j = int(np.argmax(m))
            if m[j] > 1e-6:
                self.npool += 1
                return Q[j] / m[j]
        self.nlp += 1
        r = linprog(np.zeros(d), A_ub=A, b_ub=-2 * np.ones(len(rows)),
                    bounds=[(2, None)] * d, method="highs")
        if r.status not in (0, 2):
            # Only a proved infeasibility (status 2) may prune a branch: retry other HiGHS methods,
            # and stop the graph rather than drop a branch on a numerical failure.
            for meth in ("highs-ds", "highs-ipm"):
                r = linprog(np.zeros(d), A_ub=A, b_ub=-2 * np.ones(len(rows)),
                            bounds=[(2, None)] * d, method=meth)
                if r.status in (0, 2):
                    break
            else:
                raise RuntimeError(f"LP failed with status {r.status}: {r.message}")
        if r.status == 2:
            return None
        y = r.x + self.rng.uniform(0, 0.5 / d, d)
        self.pool.append(y)
        if len(self.pool) > 400:
            self.pool = self.pool[-400:]
        return y

    def evaluate(self, choice):
        """Marginal polynomials and the clique value of the completed rule at every q."""
        n = self.n
        C = np.zeros((len(self.fams), n))
        for i, (M, Xs) in enumerate(self.fams):
            R = self.key[i]
            T = R[0] if len(R) == 1 else choice[R]
            S = next(S for S in M if S & self.U == T)
            for v in range(n):
                if S >> v & 1:
                    C[i, v] = 1
        cnt = C.T @ self.H
        for q in self.qs:
            qf = float(q)
            p = cnt @ self.basis[q]
            vals = self.Wm @ (p * p) * (2 - qf) / qf
            j = int(np.argmax(vals))
            if vals[j] > self.worst[q][0]:
                self.worst[q] = (float(vals[j]), {"cnt": cnt.astype(int).tolist(), "w": [str(t) for t in self.W[j]]})
            self.inc[q] = max(self.inc[q], float(vals[j]))

    def run(self):
        d = len(self.Uidx)
        if self.sym:
            assert d == self.n
            rows = [np.array(r, dtype=float) for r in self.sym]
            self.nnew = len(rows)
            x0 = self.feasible(rows)
            assert x0 is not None
        else:
            rows = []
            x0 = 1 + self.rng.uniform(0, 0.5 / d, d)
        self.dfs(0, rows, x0, {}, self.base.copy(), {tuple(r) for r in rows})

    def pruned(self, i, fixed):
        """The bound of the node at depth i with the given fixed part is at most the incumbent at every q."""
        if not len(self.WUm):
            return False
        u = self.suf[i]
        if i == len(self.branch):
            bound = (fixed * fixed @ self.WUm.T).max(axis=1) * self.scale
        else:
            G = self.WUm[:, None, :] * (2 * fixed + u)[None, :, :]          # (nW, nq, d)
            lo = self.starts[i]
            vals = G @ self.Sall[lo:].T                                       # (nW, nq, sets of R_i..)
            best = np.maximum.reduceat(vals, self.starts[i:] - lo, axis=2)   # (nW, nq, nfam - i)
            lin = (best * self.fmass[i:].T[None, :, :]).sum(axis=2)          # (nW, nq)
            quad = (fixed * fixed) @ self.WUm.T                               # (nq, nW)
            bound = (quad + lin.T).max(axis=1) * self.scale
        if all(bound[k] <= max(self.inc[q], self.floor[q]) + 1e-9 for k, q in enumerate(self.qs)):
            self.npruned += 1
            return True
        return False

    def dfs(self, i, rows, x, choice, fixed, rowset):
        if self.deadline is not None and time.process_time() > self.deadline:
            raise Budget()
        if i == len(self.branch):
            self.nleaf += 1
            self.evaluate(choice)
            return
        R = self.branch[i]
        # Try x's own argmax first: if x has no tie on R, scaling x up by a factor >= 1 keeps
        # every earlier constraint (differences >= 1, a >= 1) and gives margin >= 1 here, so this
        # child needs no LP.
        wts = sorted(((float(self.vec(S) @ x), S) for S in R), reverse=True)
        order = [S for _, S in wts]
        for S in order:
            child = fixed + np.outer(self.mass[R], self.ind[S])
            if self.pruned(i + 1, child):
                continue  # checked before the feasibility LP, which is the expensive part
            # Rows already on the path add no constraint (x satisfies every path row with margin >= 1),
            # so only the new distinct rows are kept: same feasible set, fewer rows for the checks and the LP.
            new, seen = [], set()
            for T in R:
                if T != S:
                    r = -(self.vec(S) - self.vec(T))
                    t = tuple(r)
                    if t not in rowset and t not in seen:
                        seen.add(t)
                        new.append(r)
            gap = min(-(r @ x) for r in new) if new else np.inf
            if gap >= 1 - 1e-9:
                y = x
            elif S == order[0] and gap > 1e-6:
                y = x / gap
            else:
                self.nnew = len(new)
                y = self.feasible(rows + new)
                if y is None:
                    continue
            choice[R] = S
            self.dfs(i + 1, rows + new, y, choice, child, rowset | seen)
            del choice[R]


class Budget(Exception):
    pass


ORDER = "mass"
SYM = True  # --no-sym turns the automorphism reduction off (for regression checks)
BUDGET = None  # CPU seconds per graph for the exact pass (--budget); None = no limit
NEAR = 1e-5  # worst values above 1 - NEAR are recomputed exactly (Fractions) and recorded


def search_graph(adj, qs, budget=None):
    """Max over the maximal supports U of the vertices of W of the restricted searches.

    Exact mode (default): prune against the incumbent, so the result is the worst clique value at each q
    (up to the 1e-9 tolerance). If the exact pass exceeds `budget` CPU seconds, each q is searched again
    on its own in certify mode: a subtree is pruned when its bound at that q is at most max(incumbent, 1).
    Then no rule exceeds max(found, 1) + 1e-9 at that q (a violation would still be reached and reported,
    since its subtree's bound exceeds 1), but the found value (from genuine rules, the exact pass's
    incumbent included) is only a lower bound for the worst value: stats["mode"] = "certify". Searching
    the q separately matters: a node is pruned only when the bound fails at every q of its search."""
    n = len(adj)
    I = indep_sets(adj)
    fams = {}
    for X in range(1 << n):
        c = [S for S in I if not S & ~X]
        a = max(popcount(S) for S in c)
        M = tuple(sorted(S for S in c if popcount(S) == a))
        fams.setdefault(M, []).append(X)
    W = stab_facets(adj, I)
    sup = set(sum(1 << u for u in range(n) if w[u] > 0) for w in W)
    sup = [U for U in sup if not any(V != U and V & U == U for V in sup)]
    worst = {q: (-1.0, None) for q in qs}
    inc = {q: -1.0 for q in qs}
    stats = {"nW": len(W), "supports": sorted(popcount(U) for U in sup), "nfam": 0, "nleaf": 0, "nlp": 0,
             "npruned": 0, "ncert": 0, "npool": 0, "mode": "exact"}

    full = (1 << n) - 1
    sym = symmetry_rows(adj) if SYM and full in sup else []
    stats["nsym"] = len(sym)

    def one(qq, floor, deadline):
        for U in sorted(sup, key=popcount):
            s = Search(adj, qq, U=U, I=I, fams=fams, W=W, inc=inc, order=ORDER, floor=floor, deadline=deadline,
                       sym=sym if U == full else None)
            try:
                s.run()
            finally:  # partial passes still found genuine rules
                stats["nfam"] += len(s.branch)
                for k in ("nleaf", "nlp", "npruned", "ncert", "npool"):
                    stats[k] += getattr(s, k)
                for q in qq:
                    if s.worst[q][0] > worst[q][0]:
                        worst[q] = s.worst[q]

    try:
        one(qs, None, time.process_time() + budget if budget is not None else None)
    except Budget:
        stats["mode"] = "certify"
        for q in qs:
            one([q], {q: 1.0}, None)
    return worst, stats


def exact_violation(adj, n, cnt, w, q):
    """Exact check of a claimed violation: w is an exact vertex of W (a normalized STAB facet,
    checked in stab_facets), p is computed exactly from the counts; violation iff sum w p^2 > c."""
    q = Fr(q)
    wr = [Fr(t) for t in w]
    I = indep_sets(adj)
    assert all(t >= 0 for t in wr) and max(sum(wr[u] for u in range(n) if S >> u & 1) for S in I) <= 1
    p = [sum(cnt[v][k] * q ** k * (1 - q) ** (n - k) for k in range(n + 1)) for v in range(n)]
    lhs = sum(wr[v] * p[v] ** 2 for v in range(n))
    return lhs > q / (2 - q), lhs / (q / (2 - q))


def from_graph6(s):
    """Adjacency bitmasks of a graph6 line (nauty's geng output; n <= 62)."""
    s = s.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        x = ord(ch) - 63
        bits.extend((x >> (5 - t)) & 1 for t in range(6))
    adj = [0] * n
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    return tuple(adj)


def to_graph6(adj):
    n = len(adj)
    bits = [(adj[i] >> j) & 1 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    return chr(n + 63) + "".join(chr(63 + sum(b << (5 - t) for t, b in enumerate(bits[k:k + 6])))
                                 for k in range(0, len(bits), 6))


def search_record(g, qs, say):
    """The JSON record of one graph: its skip reason, or the search statistics and worst values."""
    n = len(g)
    rec = {"adj": list(g)}
    why = skip_reason(g)
    if why:
        rec["skip"] = why
        return rec
    t1 = time.time()
    c1 = time.process_time()
    worst, st = search_graph(g, qs, BUDGET)
    rec.update(st)
    rec.update(secs=round(time.time() - t1, 3), cpu=round(time.process_time() - c1, 3),
               worst={str(q): round(worst[q][0], 9) for q in qs})
    # Near 1 (within NEAR), recompute the worst rule's value in Fractions: an exact lower bound
    # for the worst clique value at q (the witness is a genuine maximum rule).
    near = {}
    for q in qs:
        if worst[q][0] > 1 - NEAR:
            d = worst[q][1]
            _, r = exact_violation(g, n, d["cnt"], d["w"], q)
            near[str(q)] = {"exact_ratio": f"{float(r):.15f}", "below_1": bool(r < 1),
                            "one_minus_exact": f"{float(1 - r):.6e}"}
    if near:
        rec["exact_near_1"] = near
    viol = [q for q in qs if worst[q][0] > 1 + 1e-9]
    if viol:
        ex = {}
        for q in viol:
            d = worst[q][1]
            ok, r = exact_violation(g, n, d["cnt"], d["w"], q)
            ex[str(q)] = {"exact_violation": ok, "ratio": str(r), "cnt": d["cnt"], "w": d["w"]}
        rec["violations"] = ex
        say("VIOLATION", json.dumps(rec))
    return rec


def run_graph_file(args, qs, say):
    """--graphs FILE: graph6 lines (e.g. `geng -c 10 > g10.g6`), streamed, so memory stays small at
    n = 10. Shard I/K takes the lines with index = I mod K and writes <out>/results_<FILE>.part<I>of<K>.jsonl:
    one record per searched graph and a checkpoint {"i": last line index, "skipped": {reason: count}}
    before it and every 10000 lines. Resume: rerun the same command; it continues after the largest "i"
    in its part file (summarize.py adds up the skipped counts)."""
    si, sk = map(int, args.shard.split("/"))
    base = os.path.splitext(os.path.basename(args.graphs))[0]
    path = os.path.join(args.out, f"results_{base}.part{si}of{sk}.jsonl")
    last = -1
    if os.path.exists(path):
        with open(path) as fh:
            for line in fh:
                last = max(last, json.loads(line)["i"])
    say(f"{args.graphs} shard {si}/{sk}: resuming after line {last}")
    t0 = time.time()
    skipped = {}
    with open(args.graphs) as gf, open(path, "a") as fh:
        def flush(i):
            fh.write(json.dumps({"i": i, "skipped": dict(skipped)}) + "\n")
            fh.flush()
            skipped.clear()
        prev = last
        for gi, line in enumerate(gf):
            if gi <= last or gi % sk != si or not line.strip() or line.startswith(">"):
                continue
            g = from_graph6(line)
            if not Gr.is_connected(g):
                skipped["disconnected"] = skipped.get("disconnected", 0) + 1
            else:
                rec = search_record(g, qs, say)
                if "skip" in rec:
                    skipped[rec["skip"]] = skipped.get(rec["skip"], 0) + 1
                else:
                    flush(prev)
                    rec["i"] = gi
                    fh.write(json.dumps(rec) + "\n")
                    fh.flush()
                    say(f"line {gi} n={len(g)} W={rec['nW']} supports={rec['supports']} fams={rec['nfam']} "
                        f"leaves={rec['nleaf']} lps={rec['nlp']} {rec['secs']}s worst={max(rec['worst'].values())}")
            prev = gi
            if sum(skipped.values()) >= 10000:
                flush(gi)
        flush(prev)
    say(f"{args.graphs} shard {si}/{sk} done in {time.time() - t0:.1f}s")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nmin", type=int, default=5)
    ap.add_argument("--nmax", type=int, default=6)
    ap.add_argument("--q", default="1/20,1/10,1/5,1/3,1/2,2/3,4/5,9/10")
    ap.add_argument("--out", default="results")
    ap.add_argument("--shard", default="0/1", help="I/K: this process takes the graphs with index = I mod K "
                    "and writes results_n<N>.part<I>of<K>.jsonl (run K processes; summarize.py reads all parts)")
    ap.add_argument("--budget", type=float, default=None, help="CPU seconds per graph for the exact pass; "
                    "after it the graph is redone in certify mode (worst values become lower bounds, see search_graph)")
    ap.add_argument("--no-sym", action="store_true", help="do not reduce by automorphisms on the full support")
    ap.add_argument("--graphs", default=None, help="graph6 file (e.g. from `geng -c N`) instead of the built-in "
                    "generator; --nmin/--nmax are then ignored (see run_graph_file)")
    args = ap.parse_args()
    qs = [Fr(s) for s in args.q.split(",")]
    global BUDGET
    BUDGET = args.budget
    global SYM
    SYM = not args.no_sym
    os.makedirs(args.out, exist_ok=True)
    log = open(os.path.join(args.out, "progress.log"), "a")

    def say(*a):
        msg = time.strftime("%Y-%m-%dT%H:%M:%SZ ", time.gmtime()) + " ".join(map(str, a))
        print(msg, flush=True)
        log.write(msg + "\n")
        log.flush()

    say("start", " ".join(sys.argv))
    if args.graphs:
        run_graph_file(args, qs, say)
        return
    for n in range(args.nmin, args.nmax + 1):
        gs = [g for g in Gr.all_graphs(n, os.path.join(args.out, "graphs")) if Gr.is_connected(g)]
        si, sk = map(int, args.shard.split("/"))
        path = os.path.join(args.out, f"results_n{n}.jsonl" if sk == 1 else f"results_n{n}.part{si}of{sk}.jsonl")
        done = set()
        for p in glob.glob(os.path.join(args.out, f"results_n{n}.*jsonl")):
            with open(p) as fh:
                for line in fh:
                    done.add(tuple(json.loads(line)["adj"]))
        say(f"n={n}: {len(gs)} connected graphs, {len(done)} already done")
        t0 = time.time()
        with open(path, "a") as fh:
            for gi, g in enumerate(gs):
                if g in done or gi % sk != si:
                    continue
                rec = search_record(g, qs, say)
                if "skip" not in rec:
                    say(f"n={n} graph {gi + 1}/{len(gs)} W={rec['nW']} supports={rec['supports']} fams={rec['nfam']} "
                        f"leaves={rec['nleaf']} lps={rec['nlp']} {rec['secs']}s worst={max(rec['worst'].values())}")
                fh.write(json.dumps(rec) + "\n")
                fh.flush()
        say(f"n={n} done in {time.time() - t0:.1f}s")
    say("done")


if __name__ == "__main__":
    main()
