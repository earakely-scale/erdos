#!/usr/bin/env python3
"""Exact checks for the alpha = 2 rank facet x(V) <= 2 (see NOTES.md in this folder).

H is triangle-free, G is its complement (alpha(G) <= 2).  A generic maximum-a rule f picks the H-edge
uv inside the retained set X with the largest a_u + a_v, or, if H[X] has no edge, the max-a vertex.
The claim is  S(a, pi) = sum_v rho_v gamma_v^2 <= 2,  rho_v = pi_v (2 - pi_v),
gamma_v = P(v in f(X_{-v} + v)).

Standard library only; all arithmetic is exact (integers and Fractions).  Graphs are tuples of
adjacency bitmasks (bit u of adj[v] set iff uv is an H-edge).

Subcommands
  gen    triangle-free graphs on n <= N vertices up to isomorphism, by augmentation (a new vertex
         joined to an independent set), canonical form from the accepted ../search/graphs.py.
         Prints total and non-bipartite counts and asserts 410/107 (n = 8) and 1897/778 (n = 9).
  top2   the rule "two largest a in X" (|f| <= 2 but no triangle-free structure): exact S for
         n vertices at retention eps, and the limit 5/2.
  claim  S <= 2 exactly for every non-bipartite triangle-free H on n vertices and SAMPLES random
         generic (a, pi) per graph.
  clique Lemma C (NOTES section 2) on every triangle-free H on n vertices (bipartite ones included), RULES
         random generic a each: for every maximal H-independent set C (a clique of G), every pattern and
         every split with |K cap R cap C| = 2, the swap of its two C-vertices gives a split with
         K cap R cap C empty, and the swap map is injective; hence the split average of |K cap R cap C|
         is <= 1.  For bipartite H it also checks the split average of |K cap R| <= 2.
  split  for every non-bipartite triangle-free H on n vertices with odd girth in [OGMIN, OGMAX]:
         the largest split average of |K cap R| over all patterns, for RULES random generic a
         (or, with --abstract, random priority lists of H-edges and of vertices).
  cycle  Conjecture S7 on H = C_n (odd n in 5..13), full-support patterns only (I + D = V): the largest
         split average of |K| for RULES random generic a (or --abstract lists).  Expects > 2 on C_5
         and <= 2 for n >= 7.
"""
import argparse, os, sys, random, json, time
from fractions import Fraction
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "search"))
from graphs import canon  # noqa: E402  (accepted, t-082a71beaf)

PC = [bin(i).count("1") for i in range(1 << 13)]


# ---------------------------------------------------------------- graphs
def tf_graphs(n, memo={}):
    """Every triangle-free graph on n vertices once (canonical adjacency tuples, sorted)."""
    if n in memo:
        return memo[n]
    if n == 1:
        res = [(0,)]
    else:
        seen, res = set(), []
        m = n - 1
        for g in tf_graphs(m):
            for S in range(1 << m):
                if any(S >> v & 1 and g[v] & S for v in range(m)):
                    continue  # the new vertex's neighbourhood must be independent
                adj = [g[v] | ((S >> v & 1) << m) for v in range(m)] + [S]
                c = canon(adj)
                if c not in seen:
                    seen.add(c)
                    res.append(c)
        res.sort()
    memo[n] = res
    return res


def is_triangle_free(adj):
    n = len(adj)
    return not any(adj[u] >> v & 1 and adj[u] & adj[v] for u in range(n) for v in range(n))


def bipartite(adj):
    n, col = len(adj), [-1] * len(adj)
    for s in range(n):
        if col[s] >= 0:
            continue
        col[s], st = 0, [s]
        while st:
            v = st.pop()
            for u in range(n):
                if adj[v] >> u & 1:
                    if col[u] < 0:
                        col[u] = 1 - col[v]
                        st.append(u)
                    elif col[u] == col[v]:
                        return False
    return True


def odd_girth(adj):
    """Length of a shortest odd cycle (10**9 if bipartite)."""
    n, best = len(adj), 10 ** 9
    for s in range(n):
        dist, q = [-1] * n, [s]
        dist[s] = 0
        for v in q:
            for u in range(n):
                if adj[v] >> u & 1:
                    if dist[u] < 0:
                        dist[u] = dist[v] + 1
                        q.append(u)
                    elif dist[u] == dist[v]:
                        best = min(best, 2 * dist[v] + 1)
    return best


def edges(adj):
    n = len(adj)
    return [(u, v) for u in range(n) for v in range(u + 1, n) if adj[u] >> v & 1]


# ---------------------------------------------------------------- the rule
def generic_a(adj, rng, B=10 ** 6):
    """Random integer weights with distinct values and distinct H-edge sums (a generic rule)."""
    n, E = len(adj), edges(adj)
    while True:
        a = [rng.randrange(1, B) for _ in range(n)]
        s = [a[u] + a[v] for u, v in E]
        if len(set(a)) == n and len(set(s)) == len(s):
            return a


def rule(adj, a):
    """f[X] as a bitmask, for every X: best H-edge by a-sum, else the max-a vertex (f[0] = 0)."""
    n = len(adj)
    E = sorted(edges(adj), key=lambda e: -(a[e[0]] + a[e[1]]))
    order = sorted(range(n), key=lambda v: -a[v])
    return rule_from_orders(adj, E, order)


def rule_from_orders(adj, E, order):
    """Priority rule: the first H-edge of the list E inside X, else the first vertex of `order` in X.
    With E sorted by a-sum and `order` by a this is the maximum-a rule; arbitrary lists give the
    abstract priority rules of NOTES section 4 (not all of them come from weights)."""
    n = len(adj)
    full, f = (1 << n) - 1, [0] * (1 << n)
    for u, v in E:
        m = (1 << u) | (1 << v)
        rest = full & ~m
        S = rest
        while True:
            if not f[S | m]:
                f[S | m] = m
            if S == 0:
                break
            S = (S - 1) & rest
    for X in range(1, 1 << n):
        if not f[X]:
            for v in order:
                if X >> v & 1:
                    f[X] = 1 << v
                    break
    return f


def rule_direct(adj, a, X):
    """Definition-level rule, for the self-test: a maximum-cardinality independent set of G[X]
    (G = complement of H) of largest a-weight."""
    n = len(adj)
    vs = [v for v in range(n) if X >> v & 1]
    best = None
    for k in (2, 1):
        for S in combinations(vs, k):
            if k == 2 and not adj[S[0]] >> S[1] & 1:
                continue  # in G, an independent pair is an H-edge
            w = sum(a[v] for v in S)
            if best is None or w > best[0]:
                best = (w, sum(1 << v for v in S))
        if best is not None:
            return best[1]
    return 0


def S_exact(adj, f, m, d):
    """S = sum_v rho_v gamma_v^2 exactly, pi_v = m[v]/d (0 < m[v] < d)."""
    n = len(adj)
    W = [1]
    for v in range(n):  # W[X] = prod_{v in X} m_v prod_{v notin X} (d - m_v)
        W = [w * (d - m[v]) for w in W] + [w * m[v] for w in W]
    P = [0] * n
    for X in range(1, 1 << n):
        fx, w = f[X], W[X]
        while fx:
            b = fx & -fx
            P[b.bit_length() - 1] += w
            fx ^= b
    # p_v = P_v / d^n, gamma_v = p_v / pi_v, rho_v gamma_v^2 = (2d - m_v) P_v^2 / (m_v d^(2n))
    return sum(Fraction((2 * d - m[v]) * P[v] * P[v], m[v]) for v in range(n)) / d ** (2 * n)


def S_brute(adj, a, m, d):
    """S from the definition gamma_v = P(v in f(Y + v)), Y ~ X_{-v}, in Fractions (self-test)."""
    n, tot = len(adj), Fraction(0)
    pi = [Fraction(m[v], d) for v in range(n)]
    for v in range(n):
        others = [u for u in range(n) if u != v]
        g = Fraction(0)
        for k in range(1 << (n - 1)):
            Y, pr = 0, Fraction(1)
            for i, u in enumerate(others):
                if k >> i & 1:
                    Y |= 1 << u
                    pr *= pi[u]
                else:
                    pr *= 1 - pi[u]
            if rule_direct(adj, a, Y | (1 << v)) >> v & 1:
                g += pr
        tot += pi[v] * (2 - pi[v]) * g * g
    return tot


def random_pi(n, rng, d=1000):
    """Mixture: uniform, small, near-one and one-coordinate-tiny retention vectors.  Every numerator m_v satisfies
    0 < m_v < d (pi_v = m_v / d in (0, 1)) for every d >= 2; for d >= 10 the draws are those of the committed logs."""
    assert d >= 2
    kind = rng.randrange(4)
    if kind == 0:
        m = [rng.randrange(1, d) for _ in range(n)]
    elif kind == 1:
        m = [rng.randrange(1, max(2, d // 5)) for _ in range(n)]
    elif kind == 2:
        m = [rng.randrange(max(1, d // 2), d) for _ in range(n)]
    else:
        m = [rng.randrange(1, d) for _ in range(n)]
        for v in rng.sample(range(n), rng.randrange(1, 3)):
            m[v] = rng.randrange(1, min(10, d))
    assert all(0 < x < d for x in m), (m, d)
    return m


# ---------------------------------------------------------------- split averages
def pivots(n, f):
    """pv[Y] = {v : v in f(Y + v)} as a bitmask."""
    pv = [0] * (1 << n)
    for Y in range(1 << n):
        s = 0
        for v in range(n):
            if f[Y | (1 << v)] >> v & 1:
                s |= 1 << v
        pv[Y] = s
    return pv


def max_split(n, pv):
    """Max over patterns (I = both copies, D = exactly one copy) of the split average of |K cap R|,
    K cap R = pv[X] & pv[X'] & (X | X'), X = I + S, X' = I + (D - S).  Returns (Fraction, I, D)."""
    full, bt, bd, bI, bD = (1 << n) - 1, 0, 1, 0, 0
    for I in range(1 << n):
        rest = full & ~I
        D = rest
        while True:
            R, tot, S = I | D, 0, D
            while True:
                tot += (pv[I | S] & pv[I | (D & ~S)] & R).bit_count()
                if S == 0:
                    break
                S = (S - 1) & D
            den = 1 << D.bit_count()
            if tot * bd > bt * den:
                bt, bd, bI, bD = tot, den, I, D
            if D == 0:
                break
            D = (D - 1) & rest
    return Fraction(bt, bd), bI, bD


def maximal_independent(adj):
    n, res = len(adj), []
    for C in range(1, 1 << n):
        if any(C >> v & 1 and adj[v] & C for v in range(n)):
            continue
        if all(C >> u & 1 or adj[u] & C for u in range(n)):
            res.append(C)
    return res


def clique_swap_check(n, pv, Cs):
    """Lemma C on one rule; returns (number of swapped splits, max split average over (pattern, C))."""
    full, swaps, worst = (1 << n) - 1, 0, Fraction(0)
    for I in range(1 << n):
        rest = full & ~I
        D = rest
        while True:
            R = I | D
            for C in Cs:
                tot, image, S = 0, set(), D
                while True:
                    X, Xp = I | S, I | (D & ~S)
                    K = pv[X] & pv[Xp] & R & C
                    tot += PC[K]
                    assert PC[K] <= 2
                    if PC[K] == 2:
                        s_, t_ = K & S, K & ~S
                        assert s_ and t_ and PC[s_] == 1 and PC[t_] == 1  # one C-vertex in each copy only
                        St = (S & ~s_) | t_
                        Kt = pv[I | St] & pv[I | (D & ~St)] & R & C
                        assert Kt == 0, "swap image meets C"
                        assert St not in image, "swap map not injective"
                        image.add(St)
                        swaps += 1
                    if S == 0:
                        break
                    S = (S - 1) & D
                worst = max(worst, Fraction(tot, 1 << PC[D]))
            if D == 0:
                break
            D = (D - 1) & rest
    return swaps, worst


def _clique_worker(job):
    n, gi, adj, rules, seed = job
    rng = random.Random(seed * 100003 + gi)
    Cs = maximal_independent(adj)
    swaps, worst, wsplit = 0, Fraction(0), Fraction(0)
    for _ in range(rules):
        a = generic_a(adj, rng)
        pv = pivots(n, rule(adj, a))
        k, w = clique_swap_check(n, pv, Cs)
        swaps += k
        worst = max(worst, w)
        if bipartite(adj):
            wsplit = max(wsplit, max_split(n, pv)[0])
    return n, gi, adj, swaps, worst, wsplit


def cmd_clique(args):
    from multiprocessing import Pool
    jobs = [(n, gi, g, args.rules, args.seed) for n in args.n for gi, g in enumerate(load_graphs(n, args.cache))]
    ok, t0, tot_swaps = True, time.time(), 0
    with Pool(args.jobs) as pool:
        for n, gi, adj, swaps, worst, wsplit in pool.imap_unordered(_clique_worker, jobs):
            tot_swaps += swaps
            ok &= worst <= 1 and wsplit <= 2
            print(f"n={n} graph={gi} adj={list(adj)} bipartite={bipartite(adj)} swaps={swaps} "
                  f"max_clique_split_avg={worst}" + (f" max_split_avg={wsplit}" if bipartite(adj) else ""), flush=True)
    print(f"clique: {len(jobs)} graphs x {args.rules} rules, {tot_swaps} swaps checked, {time.time() - t0:.0f} s")
    print("clique:", "OK (Lemma C holds; bipartite split averages <= 2)" if ok else "FAIL")
    return 0 if ok else 1


# ---------------------------------------------------------------- subcommands
def cmd_gen(args):
    expect = {8: (410, 107), 9: (1897, 778)}
    ok = True
    for n in range(1, args.N + 1):
        gs = tf_graphs(n)
        assert all(is_triangle_free(g) for g in gs)
        nb = [g for g in gs if not bipartite(g)]
        og = {}
        for g in nb:
            k = odd_girth(g)
            og[k] = og.get(k, 0) + 1
        line = f"n={n}: {len(gs)} triangle-free, {len(nb)} non-bipartite, odd girth {dict(sorted(og.items()))}"
        if n in expect:
            good = (len(gs), len(nb)) == expect[n]
            ok &= good
            line += f"  expected {expect[n]}: {'OK' if good else 'FAIL'}"
        print(line, flush=True)
    if args.cache:
        with open(args.cache, "w") as fh:
            json.dump({n: [list(g) for g in tf_graphs(n)] for n in range(1, args.N + 1)}, fh)
    return 0 if ok else 1


def load_graphs(n, cache):
    if cache and os.path.exists(cache):
        with open(cache) as fh:
            d = json.load(fh)
        if str(n) in d:
            return [tuple(g) for g in d[str(n)]]
    return tf_graphs(n)


def cmd_top2(args):
    """Top-2 rule on n vertices ordered by a, retention eps: gamma_j = P(<= 1 of the j higher ones)."""
    ok = True
    for n, eps in [(4, Fraction(1, 2)), (20, Fraction(1, 10)), (200, Fraction(1, 100))]:
        rho = eps * (2 - eps)
        S = sum(rho * ((1 - eps) ** j + j * eps * (1 - eps) ** (j - 1)) ** 2 for j in range(n))
        print(f"top2 n={n} eps={eps}: S = {float(S):.6f}", flush=True)
        ok &= S > 2
    # n -> infinity at fixed eps, exactly: with r = (1-eps)^2 = 1 - rho and c = eps/(1-eps),
    # S_inf = rho * sum_j r^j (1 + j c)^2 = 1 + 2 c r / rho + c^2 r (1 + r) / rho^2  -> 5/2 as eps -> 0.
    for eps in [Fraction(1, 2), Fraction(1, 10), Fraction(1, 100), Fraction(1, 10 ** 4), Fraction(1, 10 ** 6)]:
        rho, r, c = eps * (2 - eps), (1 - eps) ** 2, eps / (1 - eps)
        S_inf = 1 + 2 * c * r / rho + c * c * r * (1 + r) / (rho * rho)
        print(f"top2 n=oo eps={eps}: S = {float(S_inf):.9f}  (5/2 - S = {float(Fraction(5, 2) - S_inf):.3e})", flush=True)
        ok &= 2 < S_inf < Fraction(5, 2)
    # Poisson limit 2 * int_0^inf (e^-t (1+t))^2 dt = 2 (1/2 + 2/4 + 2/8) = 5/2
    lim = 2 * (Fraction(1, 2) + Fraction(2, 4) + Fraction(2, 8))
    print(f"top2 Poisson limit 2*int_0^oo e^(-2t)(1+t)^2 dt = {lim}", flush=True)
    ok &= lim == Fraction(5, 2)
    print("top2:", "OK (exceeds 2, limit 5/2)" if ok else "FAIL")
    return 0 if ok else 1


def _claim_worker(job):
    n, gi, adj, samples, seed, d, selftest = job
    rng = random.Random(seed * 100003 + gi)
    worst, wit, nbad = Fraction(0), None, 0
    per_a = 5
    for s in range(0, samples, per_a):
        a = generic_a(adj, rng)
        f = rule(adj, a)
        if selftest and s == 0:
            for X in range(1 << n):
                assert f[X] == rule_direct(adj, a, X), (adj, a, X)
        for _ in range(min(per_a, samples - s)):      # the last batch honours --samples
            m = random_pi(n, rng, d)
            S = S_exact(adj, f, m, d)
            if selftest and s == 0 and _ == 0:
                assert S == S_brute(adj, a, m, d)
            if S > 2:
                nbad += 1
            if S > worst:
                worst, wit = S, (a, m)
    return n, gi, adj, worst, wit, nbad


def cmd_claim(args):
    from multiprocessing import Pool
    jobs = []
    for n in args.n:
        for gi, g in enumerate(load_graphs(n, args.cache)):
            if not bipartite(g):
                jobs.append((n, gi, g, args.samples, args.seed, args.d, args.selftest))
    t0, total_bad, worst = time.time(), 0, (Fraction(0), None)
    with Pool(args.jobs) as pool:
        for k, (n, gi, adj, w, wit, nbad) in enumerate(pool.imap_unordered(_claim_worker, jobs), 1):
            total_bad += nbad
            print(f"n={n} graph={gi} adj={list(adj)} max_S={float(w):.9f} violations={nbad}", flush=True)
            if w > worst[0]:
                worst = (w, (n, gi, list(adj), wit))
    print(f"claim: {len(jobs)} graphs x {args.samples} samples, violations {total_bad}, "
          f"max S = {float(worst[0]):.12f} = {worst[0]} at {worst[1]}, {time.time() - t0:.0f} s")
    print("claim:", "OK (S <= 2 everywhere)" if total_bad == 0 else "VIOLATION")
    return 0 if total_bad == 0 else 1


def _split_worker(job):
    n, gi, adj, rules, seed, abstract = job
    rng = random.Random(seed * 100003 + gi)
    worst, wit = Fraction(0), None
    for _ in range(rules):
        if abstract:
            E, order = edges(adj), list(range(n))
            rng.shuffle(E)
            rng.shuffle(order)
            a = (E, order)
            f = rule_from_orders(adj, E, order)
        else:
            a = generic_a(adj, rng)
            f = rule(adj, a)
        w, I, D = max_split(n, pivots(n, f))
        if w > worst:
            worst, wit = w, (a, I, D)
    return n, gi, adj, worst, wit


def cmd_split(args):
    from multiprocessing import Pool
    jobs = []
    for n in args.n:
        for gi, g in enumerate(load_graphs(n, args.cache)):
            if not bipartite(g) and args.ogmin <= odd_girth(g) <= args.ogmax:
                jobs.append((n, gi, g, args.rules, args.seed, args.abstract))
    over, t0 = 0, time.time()
    with Pool(args.jobs) as pool:
        for n, gi, adj, w, wit in pool.imap_unordered(_split_worker, jobs):
            over += w > 2
            print(f"n={n} graph={gi} odd_girth={odd_girth(adj)} adj={list(adj)} max_split_avg={w}"
                  + (f" > 2 at a={wit[0]} I={wit[1]:#b} D={wit[2]:#b}" if w > 2 else ""), flush=True)
    print(f"split: {len(jobs)} graphs x {args.rules} {'abstract priority' if args.abstract else 'maximum-a'} rules, {over} graphs with a split average > 2, "
          f"{time.time() - t0:.0f} s")
    if args.expect == "le2":
        print("split:", "OK (all <= 2)" if over == 0 else "FAIL")
        return 0 if over == 0 else 1
    if args.expect == "gt2":
        print("split:", "OK (every graph has a rule above 2)" if over == len(jobs) else "FAIL")
        return 0 if over == len(jobs) else 1
    return 0


def full_support_max(n, pv):
    """Max over I of the full-support split average (D = V - I, R = V) of |K|.  Returns (Fraction, I)."""
    full, bt, bd, bI = (1 << n) - 1, 0, 1, 0
    for I in range(1 << n):
        D = full & ~I
        tot, S = 0, D
        while True:
            tot += PC[pv[I | S] & pv[I | (D & ~S)]]
            if S == 0:
                break
            S = (S - 1) & D
        den = 1 << PC[D]
        if tot * bd > bt * den:
            bt, bd, bI = tot, den, I
    return Fraction(bt, bd), bI


def _cycle_worker(job):
    n, r, seed, abstract = job
    rng = random.Random(seed * 1000003 + 1009 * n + r)
    adj = tuple((1 << ((v + 1) % n)) | (1 << ((v - 1) % n)) for v in range(n))
    if abstract:
        E, order = edges(adj), list(range(n))
        rng.shuffle(E)
        rng.shuffle(order)
        a, f = (E, order), rule_from_orders(adj, E, order)
    else:
        a = generic_a(adj, rng)
        f = rule(adj, a)
    w, I = full_support_max(n, pivots(n, f))
    return n, w, a, I


def cmd_cycle(args):
    """Conjecture S7 on H = C_n (NOTES section 4, reduction for odd antiholes): full-support patterns only."""
    from multiprocessing import Pool
    ok, t0 = True, time.time()
    for n in args.n:
        assert 5 <= n <= 13 and n % 2 == 1
        jobs = [(n, r, args.seed, args.abstract) for r in range(args.rules)]
        worst, over, at2, wit = Fraction(0), 0, 0, None
        with Pool(args.jobs) as pool:
            for _, w, a, I in pool.imap_unordered(_cycle_worker, jobs, chunksize=4):
                over += w > 2
                at2 += w == 2
                if w > worst:
                    worst, wit = w, (a, I)
        kind = "abstract priority" if args.abstract else "maximum-a"
        print(f"cycle C_{n}: {args.rules} {kind} rules, max full-support split avg = {worst}"
              f" (at a={wit[0]} I={wit[1]:#b}), rules above 2: {over}, rules attaining 2: {at2}, "
              f"{time.time() - t0:.0f} s", flush=True)
        ok &= (over > 0) if n == 5 else (over == 0)
    print("cycle:", "OK (C_5 exceeds 2, longer odd cycles stay <= 2)" if ok else "FAIL")
    return 0 if ok else 1


def steps_check(adj, E, order):
    """NOTES section 4, 'Partial steps', on the priority rule (E, order), split by split over every pattern (I, D):
    top edge (uw = f(R) when R has an H-edge; u or w in I => K cap R within {u, w}; u, w in D on one side =>
    K cap R = {u, w} cap pv(other copy)); deleting the top edge (separating splits: K cap R = (K' cap R) u ({w} cap pv'(X'))
    u ({u} cap pv'(X)), ' = the rule on H - uw with the same lists); pair swap (|K cap R| >= 3 => an H-non-adjacent pair
    s in S cap K, t in T cap K exists, and for every such pair the swap S - s + t has s, t not in K~ and
    K~ cap R within (f(X + t) - t) u (f(X' + s) - s), so |K~ cap R| <= 2).  Returns counters."""
    n = len(adj)
    f = rule_from_orders(adj, E, order)
    pv = pivots(n, f)
    minus = {}
    for e in E:
        fe = rule_from_orders(adj, [x for x in E if x != e], order)
        minus[(1 << e[0]) | (1 << e[1])] = (fe, pivots(n, fe))
    full, cnt = (1 << n) - 1, dict(top_in_I=0, top_same=0, delete=0, swap_pairs=0, excess=0)
    for I in range(1 << n):
        rest = full & ~I
        D = rest
        while True:
            R = I | D
            top = f[R] if PC[f[R]] == 2 else 0
            S = D
            while True:
                X, Xp, T = I | S, I | (D & ~S), D & ~S
                K = pv[X] & pv[Xp] & R
                if top:
                    if top & I:
                        assert K & ~top == 0, ("top edge, u or w in I", I, D, S)
                        cnt["top_in_I"] += 1
                    elif top & S == top or top & T == top:
                        other = Xp if top & S == top else X
                        assert K == top & pv[other], ("top edge, same side", I, D, S)
                        cnt["top_same"] += 1
                    else:
                        _, pve = minus[top]
                        u, w = top & S, top & T          # u in X, w in X'
                        assert K == (pve[X] & pve[Xp] & R) | (w & pve[Xp]) | (u & pve[X]), ("deletion", I, D, S)
                        cnt["delete"] += 1
                if PC[K] >= 3:
                    cnt["excess"] += 1
                    pairs = [(sv, tv) for sv in range(n) if (K & S) >> sv & 1 for tv in range(n)
                             if (K & T) >> tv & 1 and not adj[sv] >> tv & 1]
                    assert pairs, ("no non-adjacent pair", I, D, S)
                    for sv, tv in pairs:
                        St = (S & ~(1 << sv)) | (1 << tv)
                        Kt = pv[I | St] & pv[I | (D & ~St)]
                        assert not Kt >> sv & 1 and not Kt >> tv & 1, ("swap keeps s or t", I, D, S, sv, tv)
                        bound = (f[X | (1 << tv)] & ~(1 << tv)) | (f[Xp | (1 << sv)] & ~(1 << sv))
                        assert Kt & R & ~bound == 0 and PC[Kt & R] <= 2, ("swap containment", I, D, S, sv, tv)
                        cnt["swap_pairs"] += 1
                if S == 0:
                    break
                S = (S - 1) & D
            if D == 0:
                break
            D = (D - 1) & rest
    return cnt


def _steps_worker(job):
    n, gi, adj, rules, seed = job
    rng = random.Random(seed * 100003 + gi)
    tot = {}
    for r in range(rules):
        if r % 2:
            E, order = edges(adj), list(range(n))
            rng.shuffle(E)
            rng.shuffle(order)
        else:
            a = generic_a(adj, rng)
            E = sorted(edges(adj), key=lambda e: -(a[e[0]] + a[e[1]]))
            order = sorted(range(n), key=lambda v: -a[v])
        for k, v in steps_check(adj, E, order).items():
            tot[k] = tot.get(k, 0) + v
    return n, gi, adj, tot


def cmd_steps(args):
    """Executable checks of the section-4 partial steps (top edge, deleting the top edge, corrected pair swap)."""
    from multiprocessing import Pool
    # the proper-support C5 example of section 1 (R = {0, 1, 3, 4} misses vertex 2): swap s = 0, t = 3
    adj5 = tuple((1 << ((v + 1) % 5)) | (1 << ((v - 1) % 5)) for v in range(5))
    a = [134, 847, 764, 255, 495]
    f = rule(adj5, a)
    pv = pivots(5, f)
    X, Xp = 0b10001, 0b11010
    R = X | Xp
    K = pv[X] & pv[Xp] & R
    Xt, Xpt = 0b11000, 0b10011                     # X - 0 + 3 and X' - 3 + 0
    Kt = pv[Xt] & pv[Xpt]
    bound = (f[X | 1 << 3] & ~(1 << 3)) | (f[Xp | 1] & ~1)
    print(f"steps: C5 example a={a}, X={{0,4}}, X'={{1,3,4}}: K cap R = {sorted(v for v in range(5) if K >> v & 1)}; "
          f"swap 0 <-> 3: K~ = {sorted(v for v in range(5) if Kt >> v & 1)}, K~ cap R = "
          f"{sorted(v for v in range(5) if (Kt & R) >> v & 1)}, bound (f(X+t)-t) u (f(X'+s)-s) = "
          f"{sorted(v for v in range(5) if bound >> v & 1)}", flush=True)
    assert K == 0b11001 and Kt == 0b00100 and bound == 0b10010
    assert Kt & ~bound and Kt & R & ~bound == 0     # K~ itself is not inside the bound; K~ cap R is
    adj5E = sorted(edges(adj5), key=lambda e: -(a[e[0]] + a[e[1]]))
    steps_check(adj5, adj5E, sorted(range(5), key=lambda v: -a[v]))
    jobs = []
    for n in args.n:
        for gi, g in enumerate(load_graphs(n, args.cache)):
            if not bipartite(g):
                jobs.append((n, gi, g, args.rules, args.seed))
    t0, grand = time.time(), {}
    with Pool(args.jobs) as pool:
        for n, gi, adj, tot in pool.imap_unordered(_steps_worker, jobs):
            for k, v in tot.items():
                grand[k] = grand.get(k, 0) + v
    print(f"steps: {len(jobs)} non-bipartite triangle-free graphs (n in {args.n}) x {args.rules} rules "
          f"(alternately maximum-a and abstract lists), every pattern and split: {grand}, {time.time() - t0:.0f} s")
    print("steps: OK (top edge, deletion identity and corrected pair swap hold split by split)")
    return 0


def main():
    if not __debug__:
        raise SystemExit("run without -O: the checks use assert")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("gen")
    p.add_argument("N", type=int)
    p.add_argument("--cache", default=None, help="write the graphs as JSON here")
    p = sub.add_parser("top2")
    p = sub.add_parser("claim")
    p.add_argument("--n", type=int, nargs="+", required=True)
    p.add_argument("--samples", type=int, default=1000)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--d", type=int, default=1000, help="pi_v = m_v / d")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--cache", default=None)
    p.add_argument("--selftest", action="store_true", help="also compare with the definition-level rule")
    p = sub.add_parser("clique")
    p.add_argument("--n", type=int, nargs="+", required=True)
    p.add_argument("--rules", type=int, default=5)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--cache", default=None)
    p = sub.add_parser("split")
    p.add_argument("--n", type=int, nargs="+", required=True)
    p.add_argument("--ogmin", type=int, default=5)
    p.add_argument("--ogmax", type=int, default=99)
    p.add_argument("--rules", type=int, default=100)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--cache", default=None)
    p.add_argument("--expect", choices=["le2", "gt2", "none"], default="none")
    p.add_argument("--abstract", action="store_true", help="random priority lists instead of weights")
    p = sub.add_parser("cycle")
    p.add_argument("--n", type=int, nargs="+", required=True, help="odd cycle lengths in 5..13")
    p.add_argument("--rules", type=int, default=100)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--abstract", action="store_true", help="random priority lists instead of weights")
    p = sub.add_parser("steps")
    p.add_argument("--n", type=int, nargs="+", required=True)
    p.add_argument("--rules", type=int, default=4)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--cache", default=None)
    args = ap.parse_args()
    if args.cmd == "cycle" and any(not (5 <= n <= 13 and n % 2) for n in args.n):
        ap.error("cycle lengths must be odd and in 5..13")
    if args.cmd == "claim" and (args.samples < 1 or args.d < 2):
        ap.error("need --samples >= 1 and --d >= 2")
    if args.cmd == "gen" and not 1 <= args.N <= 10:
        ap.error("N must be in 1..10")
    return {"gen": cmd_gen, "top2": cmd_top2, "claim": cmd_claim, "clique": cmd_clique, "split": cmd_split,
            "cycle": cmd_cycle, "steps": cmd_steps}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
