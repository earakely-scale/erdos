#!/usr/bin/env python3
"""Heterogeneous near-pi = 1 test of (C_max) (Erdős #530, t-26364b13f4); extends near1.py (t-7bc29bae07).

Retention pi_v = 1 - d_v eps^{r_v} with integers d_v >= 1, r_v >= 1 (the direction (d, r)); the homogeneous
case of near1.py is d = r = 1. With c_v = pi_v/(2 - pi_v) and a normalized nonclique STAB facet w.x <= 1,
    D(eps) = 1 - sum_v w_v p_v^2 / c_v,   1/c_v = g_v(eps) = (1 + d_v eps^{r_v}) / (1 - d_v eps^{r_v}).
P(deleted set = S) = eps^{r(S)} d^S prod_{u not in S} (1 - d_u eps^{r_u})  (r(S) = sum r_s, d^S = prod d_s),
so p_v = sum_S c_S(eps) [v in f(V - S)] with c_S = eps^{r(S)} d^S (1 + O(eps)): the eps^j coefficient of D
depends only on f on the sets V - S with r(S) <= j ("layer" r(S)).

Weighted layer identity [proved, NOTES "Heterogeneous near pi = 1"]: with I = f(V),
    D_j = Base_j - 2 sum_{r(S) = j} d^S w(I cap f(V - S)),
Base_j depending only on the layers < j. The script asserts it at every layer on every witness rule.

Search (every deterministic maximum rule; this decides the question for every maximum rule, randomized too,
as in near1.py's mode 'all': D is concave in p and the vertices of the marginal polytope are generic-a rules).
Order m: a layer-j contribution enters P^(i) for i >= j, so D_m is affine in the layers j with 2j > m jointly
(two of them multiply only at order >= j + j' > m), with slopes read off the fixed layers. So:
  - at even m = 2j, layer j is fixed: its distinct contribution vectors (on supp w) are enumerated (deduped),
    or, at m = K, minimized exactly by a DP over its order-j vector (D_K is quadratic in it, affine in the rest);
  - then min D_m is separable over the pending sets; > 0 settles the branch at order m, < 0 is a violation
    (rechecked by an exact direct computation at a small rational eps), = 0 restricts every pending set to its
    argmin and goes on to m + 1. D_1 = ... = D_K = 0 is "undecided at K".
"""
import argparse, itertools, json, os, random, sys, time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import near1  # noqa: E402
from near1 import Graph, bits, popcount, is_clique_facet  # noqa: E402

CAP = 200000  # distinct contribution vectors kept per branching layer


def pmul(a, b, K):
    out = [0] * (K + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(K + 1 - i):
                if b[j]:
                    out[i + j] += x * b[j]
    return out


def set_coeffs(n, d, r, K):
    """{S: [eps^i] P(deleted set = S), i = 0..K} for every S with r(S) <= K (S = 0 included); integers."""
    one = [[1] + [0] * K for _ in range(n)]
    fac = []
    for u in range(n):
        f = [0] * (K + 1)
        f[0] = 1
        if r[u] <= K:
            f[r[u]] = -d[u]
        fac.append(f)
    out = {}
    for S in range(1 << n):
        rs = sum(r[u] for u in bits(S))
        if rs > K:
            continue
        poly = [0] * (K + 1)
        ds = 1
        for u in bits(S):
            ds *= d[u]
        poly[rs] = ds
        for u in range(n):
            if not S >> u & 1:
                poly = pmul(poly, fac[u], K)
        out[S] = poly
    del one
    return out


def gcoef(dv, rv, K):
    """[eps^c] (1 + d eps^r)/(1 - d eps^r), c = 0..K."""
    g = [0] * (K + 1)
    g[0] = 1
    k = 1
    while k * rv <= K:
        g[k * rv] = 2 * dv ** k
        k += 1
    return g


def D_coef(P, w, g, sup, m):
    """eps^m coefficient of D = 1 - sum_v w_v P_v(eps)^2 g_v(eps) from P[v][0..m]."""
    tot = Fr(1) if m == 0 else Fr(0)
    for v in sup:
        Pv, gv = P[v], g[v]
        s = 0
        for i in range(m + 1):
            s += sum(Pv[t] * Pv[i - t] for t in range(i + 1)) * gv[m - i]
        tot -= w[v] * s
    return tot


def series(rule, I, w, sup, cS, g, K):
    """D_0..D_K of a (partial) rule {S: f(V - S)} (S = 0 -> I), layer by layer from the coefficients cS."""
    P = {v: [0] * (K + 1) for v in sup}
    for S, T in list(rule.items()) + [(0, I)]:
        if S not in cS:
            continue
        for v in sup:
            if T >> v & 1:
                for i in range(K + 1):
                    P[v][i] += cS[S][i]
    return [D_coef(P, w, g, sup, m) for m in range(K + 1)]


def direct_series(adj, f, w, d, r, K):
    """Independent check: D_0..D_K from p_v(eps) as exact polynomials over all 2^n retained sets X."""
    n = len(adj)
    deg = sum(r) + 1
    p = [[0] * (deg + 1) for _ in range(n)]
    for X in range(1 << n):
        poly = [1]
        for u in range(n):
            fac = [0] * (r[u] + 1)
            if X >> u & 1:
                fac[0], fac[r[u]] = 1, -d[u]
            else:
                fac[r[u]] = d[u]
            new = [0] * (len(poly) + r[u])
            for i, x in enumerate(poly):
                if x:
                    for j, y in enumerate(fac):
                        if y:
                            new[i + j] += x * y
            poly = new
        for v in bits(f[X]):
            for i, x in enumerate(poly):
                p[v][i] += x
    D = [Fr(1)] + [Fr(0)] * K
    for v in range(n):
        if w[v]:
            g = gcoef(d[v], r[v], K)
            pv = p[v][:K + 1] + [0] * max(0, K + 1 - len(p[v]))
            sq = pmul(pv, pv, K)
            prod = pmul(sq, g, K)
            for m in range(K + 1):
                D[m] -= w[v] * prod[m]
    return D


def direct_D(adj, f, w, d, r, eps):
    """D(eps) exactly, p over all 2^n retained sets, pi_v = 1 - d_v eps^{r_v}."""
    n = len(adj)
    pi = [1 - d[u] * Fr(eps) ** r[u] for u in range(n)]
    p = [Fr(0)] * n
    for X in range(1 << n):
        pr = Fr(1)
        for u in range(n):
            pr *= pi[u] if X >> u & 1 else 1 - pi[u]
        for v in bits(f[X]):
            p[v] += pr
    return 1 - sum(Fr(w[v]) * p[v] ** 2 * (2 - pi[v]) / pi[v] for v in range(n) if w[v])


class Ctx:
    """Per-graph data shared by all directions: facets, maximum families of V - S for |S| <= Kmax."""

    def __init__(self, adj, facets, Kmax):
        self.adj = tuple(adj)
        self.G = G = Graph(adj)
        self.n = n = G.n
        self.nclique = sum(1 for w in facets if is_clique_facet(adj, w))
        self.facets = [tuple(Fr(x) for x in w) for w in facets if not is_clique_facet(adj, w)]
        self.alpha, self.MV = G.fam(G.full)
        self.fams = {S: G.fam(G.full & ~S)[1] for S in range(1, 1 << n) if popcount(S) <= Kmax}


def test_direction(ctx, d, r, K, check=True):
    """Every (I, facet) cell for the direction (d, r) to order K. Returns a near1-style record."""
    n = ctx.n
    cS = set_coeffs(n, d, r, K)
    g = [gcoef(d[v], r[v], K) for v in range(n)]
    lay = {S: sum(r[u] for u in bits(S)) for S in cS if S}
    st = {"facets": len(ctx.facets), "clique_facets": ctx.nclique, "I": 0, "nodes": 0, "settled": {},
          "undecided": [], "violations": [], "maxorder": 0}
    for I in ctx.MV:
        live = [w for w in ctx.facets if sum(w[u] for u in bits(I)) == 1]
        if live:
            st["I"] += 1
        for w in live:
            o = cell(ctx, I, w, d, r, K, cS, g, lay, st, check)
            st["settled"][str(o)] = st["settled"].get(str(o), 0) + 1
            if o != "U":
                st["maxorder"] = max(st["maxorder"], o)
    return st


def cell(ctx, I, w, d, r, K, cS, g, lay, st, check):
    """Max leading order over all deterministic maximum rules with f(V) = I for the facet w ('U' if some rule
    has D_1 = ... = D_K = 0); violations and undecided rules are appended to st."""
    n = ctx.n
    sup = [v for v in range(n) if w[v]]
    smask = sum(1 << v for v in sup)
    P0 = {v: [(I >> v & 1) * cS[0][i] for i in range(K + 1)] for v in sup}
    opts0 = {}
    for S, j in lay.items():
        seen = {}
        for T in ctx.fams[S]:
            seen.setdefault(T & smask, T)
        opts0[S] = sorted(seen.items())  # [(T cap supp w, a representative T)]
    res = {"order": 0}

    def wI(T):
        return sum(w[u] for u in bits(I & T))

    def finish(kind, m, val, rule, capped=False):
        """Witness rule: assert the series and the layer identity, record."""
        st["nodes"] += 1
        if capped:
            st["capped"] = st.get("capped", 0) + 1
        elif check:
            Dser = series(rule, I, w, sup, cS, g, m)
            assert all(x == 0 for x in Dser[:m]) and Dser[m] == val, ("series mismatch", Dser, m, val)
            for j in range(1, m + 1):
                base = series({S: (0 if lay.get(S) == j else T) for S, T in rule.items()}, I, w, sup, cS, g, j)[j]
                lj = sum(cS[S][j] * wI(T) for S, T in rule.items() if lay.get(S) == j)
                assert Dser[j] == base - 2 * lj, "layer identity failed"
        if kind == "U":
            res["order"] = "U"
            if len(st["undecided"]) < 50:
                st["undecided"].append({"I": I, "facet": [str(x) for x in w], "K": K, "d": list(d), "r": list(r),
                                        "rule": {str(S): T for S, T in sorted(rule.items())}})
            return
        if res["order"] != "U":
            res["order"] = max(res["order"], m)
        if kind == "V":
            st["violations"].append({"I": I, "facet": [str(x) for x in w], "order": m, "Dj": str(val),
                                     "d": list(d), "r": list(r),
                                     "rule": {str(S): T for S, T in sorted(rule.items())}})

    def addvec(P, S, T, scale=1):
        for v in sup:
            if T >> v & 1:
                c = cS[S]
                for i in range(K + 1):
                    P[v][i] += scale * c[i]

    def solve(m, P, opts, choice):
        while m <= K:
            j = m // 2
            Lj = [S for S in opts if lay[S] == j] if m % 2 == 0 else []
            if Lj:
                if m == K:
                    return dp_last(m, j, Lj, P, opts, choice)
                # DP over the sets of layer j, deduped by the contribution vector on supp w
                cur = {tuple(tuple(P[v]) for v in sup): []}
                for S in Lj:
                    nxt = {}
                    for key, picks in cur.items():
                        for Ts, T in opts[S]:
                            k2 = tuple(tuple(key[a][i] + ((Ts >> v) & 1) * cS[S][i] for i in range(K + 1))
                                       for a, v in enumerate(sup))
                            if k2 not in nxt:
                                nxt[k2] = picks + [(S, T)]
                    cur = nxt
                    if len(cur) > CAP:
                        finish("U", m, Fr(0), dict(choice), capped=True)
                        return
                rest = {S: o for S, o in opts.items() if lay[S] != j}
                for key, picks in cur.items():
                    P2 = {v: list(key[a]) for a, v in enumerate(sup)}
                    ch2 = dict(choice)
                    ch2.update(picks)
                    solve(m, P2, rest, ch2)
                return
            # all layers <= m/2 are fixed: D_m is affine in the pending sets
            const = D_coef(P, w, g, sup, m)
            part = {v: [0] * (m + 1) for v in sup}
            for v in sup:
                for i in range(j + 1, m + 1):
                    part[v][i] = -2 * w[v] * sum(P[v][b] * g[v][m - i - b] for b in range(m - i + 1))
            tot, nopts, pick = const, {}, {}
            for S, ol in opts.items():
                jS = lay[S]
                if jS > m:
                    nopts[S] = ol
                    continue
                c = cS[S]
                lin = [sum(c[i] * part[v][i] for v in bits(Ts) for i in range(jS, m + 1)) for Ts, _ in ol]
                mn = min(lin)
                tot += mn
                nopts[S] = [o for o, x in zip(ol, lin) if x == mn]
                pick[S] = nopts[S][0][1]
            if tot != 0:
                rule = dict(choice)
                rule.update(pick)
                finish("S" if tot > 0 else "V", m, tot, rule)
                return
            opts = nopts
            m += 1
        rule = dict(choice)
        rule.update({S: o[0][1] for S, o in opts.items()})
        finish("U", K, Fr(0), rule)

    def dp_last(m, j, Lj, P, opts, choice):
        """m = 2j = K: min D_m over layer j (DP over its order-j vector y, min of its affine rest) and the
        pending layers (separable)."""
        part = {v: [0] * (m + 1) for v in sup}
        for v in sup:
            for i in range(j + 1, m + 1):
                part[v][i] = -2 * w[v] * sum(P[v][b] * g[v][m - i - b] for b in range(m - i + 1))
        cur = {tuple(0 for _ in sup): (0, [])}
        for S in Lj:
            c = cS[S]
            nxt = {}
            for y, (A, picks) in cur.items():
                for Ts, T in opts[S]:
                    y2 = tuple(y[a] + ((Ts >> v) & 1) * c[j] for a, v in enumerate(sup))
                    A2 = A + sum(c[i] * part[v][i] for v in bits(Ts) for i in range(j + 1, m + 1))
                    old = nxt.get(y2)
                    if old is None or A2 < old[0]:
                        nxt[y2] = (A2, picks + [(S, T)])
            cur = nxt
            if len(cur) > CAP:
                finish("U", m, Fr(0), dict(choice), capped=True)
                return
        best = None
        for y, (A, picks) in cur.items():
            P2 = {v: P[v][:] for v in sup}
            for a, v in enumerate(sup):
                P2[v][j] += y[a]
            val = D_coef(P2, w, g, sup, m) + A
            if best is None or val < best[0]:
                best = (val, picks)
        tot, picks = best
        pick = {}
        for S, ol in opts.items():
            jS = lay[S]
            if jS == j or jS > m:
                continue
            lin = [sum(cS[S][i] * part[v][i] for v in bits(Ts) for i in range(jS, m + 1)) for Ts, _ in ol]
            mn = min(lin)
            tot += mn
            pick[S] = ol[lin.index(mn)][1]
        rule = dict(choice)
        rule.update(picks)
        rule.update(pick)
        finish("S" if tot > 0 else "V" if tot < 0 else "U", m, tot, rule)

    solve(1, P0, opts0, {})
    return res["order"]


# ---------------------------------------------------------------- drivers

def complete(ctx, rule, I):
    """Full deterministic rule {X: f(X)} from a record rule {S: f(V - S)}: f(V) = I, first maximum set elsewhere."""
    G = ctx.G
    part = {G.full & ~int(S): T for S, T in rule.items()}
    part[G.full] = I
    return {X: part.get(X, G.fam(X)[1][0]) for X in range(1 << G.n)}


def recheck_violation(ctx, v):
    """Direct recheck of a violation record: the completed rule's direct series has leading coefficient Dj at
    the recorded order, and D(eps) < 0 at an explicit rational eps = 10^-k."""
    f = complete(ctx, v["rule"], v["I"])
    w = [Fr(x) for x in v["facet"]]
    ser = direct_series(ctx.adj, f, w, v["d"], v["r"], v["order"])
    ok = all(x == 0 for x in ser[:-1]) and ser[-1] == Fr(v["Dj"])
    for k in range(1, 13):
        eps = Fr(1, 10 ** k)
        D = direct_D(ctx.adj, f, w, v["d"], v["r"], eps)
        if D < 0:
            return {"series_ok": ok, "eps": str(eps), "D": str(D)}
    return {"series_ok": ok, "eps": None}


def run_direction(ctx, d, r, K, Kmax):
    t = time.process_time()
    while True:
        st = test_direction(ctx, d, r, K)
        if not st["undecided"] or K >= Kmax:
            break
        K += 1
    for v in st["violations"]:
        v["direct"] = recheck_violation(ctx, v)
    st["K"] = K
    st["cpu"] = time.process_time() - t
    return st


def automorphisms(adj):
    n = len(adj)
    E = {(u, v) for u in range(n) for v in bits(adj[u])}
    return [p for p in itertools.permutations(range(n)) if all((p[u], p[v]) in E for u, v in E)]


def orbit_reps(vectors, auts):
    """Lexicographically least representative of each orbit of the vectors under the permutations."""
    out = set()
    for x in vectors:
        out.add(min(tuple(x[p.index(i)] for i in range(len(x))) for p in auts))
    return sorted(out)


def cycle(n):
    adj = [0] * n
    for i in range(n):
        adj[i] |= 1 << (i + 1) % n
        adj[(i + 1) % n] |= 1 << i
    return tuple(adj)


SMALL = {"C5": cycle(5), "C7": cycle(7),
         "W6": tuple(list(cycle(5)) + [0]),  # filled below: hub 5 joined to the rim
         "A7": near1.complement(cycle(7))}
SMALL["W6"] = tuple([x | 1 << 5 for x in cycle(5)] + [31])

FACETS = {}


def facets_of(adj):
    key = ",".join(map(str, adj))
    if key not in FACETS:
        G = Graph(adj)
        FACETS[key] = [[str(x) for x in w] for w in near1.stab_facets(adj, G.isets)]  # qhull, checked exactly
    fs = [tuple(Fr(x) for x in w) for w in FACETS[key]]
    check_facets(adj, fs)
    return fs


def check_facets(adj, fs):
    """Exact: w >= 0, max over independent sets of w(I) = 1, tight vectors of rank n (as near1.stab_facets)."""
    G = Graph(adj)
    for w in fs:
        assert min(w) >= 0
        vals = [sum(w[u] for u in bits(S)) for S in G.isets]
        assert max(vals) == 1
        assert near1.rank01([S for S, x in zip(G.isets, vals) if x == 1], G.n) == G.n


def directions_for(adj, ndirs, seed):
    rng = random.Random(f"{seed}:{','.join(map(str, adj))}")
    n = len(adj)
    return [([rng.randint(1, 4) for _ in range(n)], [rng.randint(1, 2) for _ in range(n)]) for _ in range(ndirs)]


def run_graph(job):
    """One graph, many directions: an aggregated JSON record."""
    adj, facets, dirs, K, Kmax = job
    t = time.process_time()
    ctx = Ctx(adj, facets, Kmax)
    rec = {"adj": list(adj), "n": len(adj), "dirs": len(dirs), "facets": len(ctx.facets),
           "clique_facets": ctx.nclique, "settled": {}, "maxorder": 0, "K": {}, "undecided": [], "violations": [],
           "capped": 0, "dir_maxorder": {}}
    for d, r in dirs:
        st = run_direction(ctx, d, r, K, Kmax)
        for k, c in st["settled"].items():
            rec["settled"][k] = rec["settled"].get(k, 0) + c
        rec["maxorder"] = max(rec["maxorder"], st["maxorder"])
        rec["dir_maxorder"][str(st["maxorder"])] = rec["dir_maxorder"].get(str(st["maxorder"]), 0) + 1
        rec["K"][str(st["K"])] = rec["K"].get(str(st["K"]), 0) + 1
        rec["undecided"] += st["undecided"][:5]
        rec["violations"] += st["violations"]
        rec["capped"] += st.get("capped", 0)
    rec["cpu"] = round(time.process_time() - t, 3)
    return rec


def summarize(label, recs, say):
    agg = {"graphs": len(recs), "dirs": 0, "cells": 0, "settled": {}, "maxorder": {}, "K": {}, "undecided_cells": 0,
           "violations": 0, "capped": 0, "cpu": 0.0, "maxcpu": 0.0}
    for r in recs:
        agg["dirs"] += r["dirs"]
        for k, c in r["settled"].items():
            agg["settled"][k] = agg["settled"].get(k, 0) + c
            agg["cells"] += c
        agg["undecided_cells"] += r["settled"].get("U", 0)
        mo = str(r["maxorder"])
        agg["maxorder"][mo] = agg["maxorder"].get(mo, 0) + 1
        for k, c in r["K"].items():
            agg["K"][k] = agg["K"].get(k, 0) + c
        agg["violations"] += len(r["violations"])
        agg["capped"] += r["capped"]
        agg["cpu"] += r["cpu"]
        agg["maxcpu"] = max(agg["maxcpu"], r["cpu"])
    so = lambda dct: dict(sorted(dct.items(), key=lambda kv: (len(kv[0]), kv[0])))
    say(f"{label}: {agg['graphs']} graphs, {agg['dirs']} directions, {agg['cells']} tight (direction, I, facet) cells; "
        f"cells by max leading order over rules {so(agg['settled'])}; graphs by max leading order {so(agg['maxorder'])}; "
        f"directions by final K {so(agg['K'])}; UNDECIDED cells {agg['undecided_cells']} (cap exits {agg['capped']}); "
        f"VIOLATIONS {agg['violations']}; cpu {agg['cpu']:.1f} s (max {agg['maxcpu']:.2f} s per graph)")
    return agg


def run_batch(label, graphs, args, say):
    import multiprocessing as mp
    path = os.path.join(args.out, f"near1het_{label}.jsonl")
    old = []
    if args.resume and os.path.exists(path):
        with open(path) as fh:
            text = fh.read()
        keep = text if text.endswith("\n") else text[:text.rfind("\n") + 1]
        if keep != text:
            with open(path, "w") as fh:
                fh.write(keep)
        old = [json.loads(line) for line in keep.splitlines() if line.strip()]
        say(f"  {label}: resuming, {len(old)} records already in {path}")
    os.makedirs(args.out, exist_ok=True)
    done = {tuple(r["adj"]) for r in old}
    todo = [g for g in graphs if tuple(g) not in done]
    jobs = [(tuple(g), facets_of(g), directions_for(g, args.dirs, args.seed), args.K, args.Kmax) for g in todo]
    save_facets(args.facets)
    recs = list(old)
    t0 = time.time()
    with open(path, "a" if args.resume else "w") as out, mp.Pool(args.jobs) as pool:
        for rec in pool.imap(run_graph, jobs, chunksize=2):
            recs.append(rec)
            out.write(json.dumps(rec) + "\n")
            out.flush()
            for v in rec["violations"]:
                say(f"VIOLATION {label}: adj {rec['adj']} {json.dumps(v)}")
            if len(recs) % 250 == 0:
                say(f"  {label}: {len(recs)}/{len(graphs)} graphs, {time.time() - t0:.0f} s")
    say(f"  {label}: wall {time.time() - t0:.1f} s for {len(todo)} new graphs")
    return summarize(label, recs, say)


def run_small(name, K, Kmax, say):
    """Every d in {1,2}^V with r = 1, and every r in {1,2}^V with d = 1, up to automorphisms."""
    adj = SMALL[name]
    n = len(adj)
    auts = automorphisms(adj)
    ctx = Ctx(adj, facets_of(adj), Kmax)
    tot = {"dirs": 0, "settled": {}, "U": 0, "V": 0}
    for kind in ("d", "r"):
        reps = orbit_reps(itertools.product((1, 2), repeat=n), auts)
        for x in reps:
            d, r = (list(x), [1] * n) if kind == "d" else ([1] * n, list(x))
            st = run_direction(ctx, d, r, K, Kmax)
            tot["dirs"] += 1
            for k, c in st["settled"].items():
                tot["settled"][k] = tot["settled"].get(k, 0) + c
            tot["U"] += st["settled"].get("U", 0)
            tot["V"] += len(st["violations"])
            say(f"{name} d={''.join(map(str, d))} r={''.join(map(str, r))}: K {st['K']} cells {json.dumps(st['settled'])} "
                f"maxorder {st['maxorder']} undecided {len(st['undecided'])} violations {len(st['violations'])}")
            for v in st["violations"]:
                say(f"VIOLATION {name}: {json.dumps(v)}")
    say(f"{name}: {len(auts)} automorphisms, {tot['dirs']} directions (orbits), cells by max leading order "
        f"{json.dumps(tot['settled'])}, UNDECIDED {tot['U']}, VIOLATIONS {tot['V']}")
    return tot


def c5_regression(say):
    """d = r = 1: the C5 value of 39917 (eps^2 coefficient 4 with w = 1, rhs 2) by both series routines."""
    adj = SMALL["C5"]
    f = near1.rule_full(adj, [100, 11, 102, 30, 40])
    w = [Fr(1, 2)] * 5
    G = Graph(adj)
    cS = set_coeffs(5, [1] * 5, [1] * 5, 4)
    g = [gcoef(1, 1, 4)] * 5
    s1 = series({S: f[G.full & ~S] for S in cS if S}, f[G.full], w, range(5), cS, g, 4)
    s2 = direct_series(adj, f, w, [1] * 5, [1] * 5, 4)
    s3 = near1.series_D(adj, f, w, 4)
    assert s1 == s2 == s3 and 2 * s1[2] == 4, (s1, s2, s3)
    say(f"C5 a=[100, 11, 102, 30, 40], d = r = 1: D coefficients eps^0..4 {[str(x) for x in s1]} "
        f"(layer series = direct series = near1.series_D); 39917 normalization eps^2 coefficient {2 * s1[2]}")


def reproduce(n, say):
    """d = r = 1 against near1.py's committed mode-'all' records (results/near1_searched_n<n>_all.jsonl)."""
    keys = ("facets", "clique_facets", "I", "settled", "maxorder")
    recs = [json.loads(line) for line in open(os.path.join(HERE, "results", f"near1_searched_n{n}_all.jsonl"))]
    same = 0
    for rec in recs:
        adj = tuple(rec["adj"])
        ctx = Ctx(adj, facets_of(adj), 4)
        st = test_direction(ctx, [1] * n, [1] * n, 4)
        mine = {k: st[k] for k in keys}
        theirs = {k: rec[k] for k in keys}
        assert not st["violations"] and not st["undecided"] and not rec["violations"] and not rec["undecided"]
        assert mine == theirs, (adj, mine, theirs)
        same += 1
        say(f"  n={n} adj {list(adj)}: {json.dumps(mine)} = near1")
    say(f"reproduce n = {n}: {same}/{len(recs)} records equal to near1's (facets, clique_facets, I, settled, maxorder)")


def selftest(samples, say):
    """Layer series = direct polynomial series on random generic rules and random directions (n = 5..8 graphs)."""
    rng = random.Random(20261215)
    graphs = [SMALL["C5"], SMALL["W6"], SMALL["A7"]] + [tuple(json.loads(l)["adj"]) for l in
                                                        open(os.path.join(HERE, "results", "near1_searched_n8_all.jsonl"))][:5]
    cnt = 0
    for adj in graphs:
        n = len(adj)
        G = Graph(adj)
        for _ in range(samples):
            d = [rng.randint(1, 4) for _ in range(n)]
            r = [rng.randint(1, 2) for _ in range(n)]
            f = near1.rule_full(adj, [rng.randint(1, 10 ** 9) for _ in range(n)])
            K = 6
            cS = set_coeffs(n, d, r, K)
            g = [gcoef(d[v], r[v], K) for v in range(n)]
            for w in facets_of(adj):
                s1 = series({S: f[G.full & ~S] for S in cS if S}, f[G.full], w, [v for v in range(n) if w[v]], cS, g, K)
                assert s1 == direct_series(adj, f, w, d, r, K)
                cnt += 1
    say(f"selftest: layer series = direct series through eps^6 on {cnt} (graph, direction, rule, facet) samples")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--c5", action="store_true", help="C5 regression of 39917 (d = r = 1)")
    ap.add_argument("--reproduce", type=int, nargs="*", default=[], help="d = r = 1 vs near1's records on searched n")
    ap.add_argument("--selftest", type=int, default=0, metavar="SAMPLES", help="series = direct series samples per graph")
    ap.add_argument("--small", nargs="*", default=[], help="exhaustive directions up to symmetry on C5 C7 W6 A7")
    ap.add_argument("--searched", type=int, nargs="*", default=[], help="random directions on the searched graphs")
    ap.add_argument("--alpha2", type=int, nargs="*", default=[], help="random directions on imperfect alpha = 2 graphs")
    ap.add_argument("--dirs", type=int, default=50, help="random directions per graph")
    ap.add_argument("--seed", type=str, default="t-26364b13f4")
    ap.add_argument("-K", type=int, default=4, help="first order tried")
    ap.add_argument("--Kmax", type=int, default=8, help="raise K up to this while cells are undecided")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--out", type=str, default="results")
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--cache", type=str, help="near1's triangle-free graph cache directory")
    ap.add_argument("--facets", type=str, help="JSON cache of the STAB facets (read if present, written after)")
    args = ap.parse_args()

    def say(*a):
        print(*a, flush=True)

    if args.facets and os.path.exists(args.facets):
        import gzip
        with (gzip.open if args.facets.endswith(".gz") else open)(args.facets, "rt") as fh:
            FACETS.update(json.load(fh))
    t0 = time.time()
    if args.c5:
        c5_regression(say)
    if args.selftest:
        selftest(args.selftest, say)
    for n in args.reproduce:
        reproduce(n, say)
    for name in args.small:
        run_small(name, args.K, args.Kmax, say)
    for n in args.searched:
        gs = near1.searched_graphs(n)
        say(f"searched n = {n}: {len(gs)} graphs, {args.dirs} random directions each (d in 1..4, r in 1..2, seed {args.seed})")
        run_batch(f"searched_n{n}", gs, args, say)
    if args.alpha2:
        tf = near1.triangle_free_cached(max(args.alpha2), args.cache, say)
        for n in sorted(args.alpha2):
            nb = [near1.complement(g) for g in tf[n] if not near1.is_bipartite(g)]
            say(f"alpha2 n = {n}: {len(nb)} imperfect alpha = 2 graphs, {args.dirs} random directions each")
            run_batch(f"alpha2_n{n}", nb, args, say)
    save_facets(args.facets)
    say(f"done, wall {time.time() - t0:.1f} s")


def save_facets(path):
    if path:
        import gzip
        with (gzip.open if path.endswith(".gz") else open)(path, "wt") as fh:
            json.dump(dict(sorted(FACETS.items())), fh, separators=(",", ":"))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are asserts")
    main()
