"""Structure census of one graph (U, adj) for t-a556ec22f7: induced odd holes by length, odd antiholes, odd wheels,
claws, clique-cutset atoms, and h-perfection with exact certificates.

h-perfect: STAB(G) is cut out by x >= 0, the clique inequalities and the odd-hole inequalities x(H) <= (|H|-1)/2.
  * Certified h-perfect atoms: perfect atoms (no odd hole, no odd antihole: strong perfect graph theorem) and atoms that
    are an odd hole.  A graph is h-perfect iff every clique-cutset atom is (clique sums keep STAB(G) = intersection of
    the pieces' STAB, Chvátal 1975, and every hole lies inside one atom).
  * Certified non-h-perfect: an induced odd wheel W_k (k >= 5 odd) or odd antihole C̄_k (k >= 7 odd).  For each one found,
    `wheel_point` / `antihole_point` build the fractional point and verify EXACTLY (Fractions) that it satisfies every
    clique and odd-hole inequality of the induced subgraph and beats its stability number for the stated weights; the
    point extended by 0 then lies in the graph's relaxation (h-perfection is closed under induced subgraphs).
  * Other atoms: 'undecided' (reported with size and holes).
Deletion bounds (vertices): upper = greedy deletion until every atom is certified h-perfect; lower = number of
vertex-disjoint certified obstructions found greedily.  Both exact for the graph, the lower one a valid bound."""
import itertools
from collections import Counter
from fractions import Fraction as Fr


def components(U, adj):
    seen, comps = set(), []
    for s in sorted(U):
        if s in seen: continue
        comp, stack = [], [s]
        seen.add(s)
        while stack:
            v = stack.pop(); comp.append(v)
            for z in adj[v]:
                if z in U and z not in seen: seen.add(z); stack.append(z)
        comps.append(comp)
    return comps


def sub(A, adj):
    A = set(A)
    return {v: adj[v] & A for v in A}


def holes(U, adj, kmax):
    """induced cycles of length 4..kmax in G[U], as frozensets (each once): DFS over induced paths from the minimum vertex"""
    out = []
    for s in sorted(U):
        stack = [(s, [s])]
        while stack:
            v, path = stack.pop()
            for z in adj[v]:
                if z <= s or z in path: continue
                if len(path) == 1:
                    stack.append((z, path + [z])); continue
                inner = path[1:-1]
                if any(z in adj[y] for y in inner): continue
                closes = s in adj[z]
                k = len(path) + 1
                if closes:
                    if k >= 4 and path[1] < z:
                        out.append(frozenset(path + [z]))
                    continue
                if k < kmax:
                    stack.append((z, path + [z]))
    return out


def max_cliques(A, adj):
    A = set(A); out = []
    def bk(R, P, X):
        if not P and not X: out.append(frozenset(R)); return
        for v in list(P):
            bk(R | {v}, P & adj[v], X & adj[v]); P = P - {v}; X = X | {v}
    bk(set(), set(A), set())
    return out


def alpha_w(A, adj, w):
    A = sorted(A); best = 0
    def go(i, chosen, val):
        nonlocal best
        if val + sum(w[v] for v in A[i:]) <= best: return
        if i == len(A): best = max(best, val); return
        v = A[i]
        if not (adj[v] & chosen): go(i + 1, chosen | {v}, val + w[v])
        go(i + 1, chosen, val)
    go(0, frozenset(), 0)
    return best


def check_point(A, adj, x, w):
    """exact: x satisfies x >= 0, all clique and all odd-hole inequalities of G[A], and w.x > alpha_w(G[A])"""
    S = sub(A, adj)
    assert all(x[v] >= 0 for v in A)
    for K in max_cliques(A, S):
        assert sum(x[v] for v in K) <= 1
    for H in holes(A, S, len(A)):
        if len(H) % 2:
            assert sum(x[v] for v in H) <= Fr(len(H) - 1, 2)
    val = sum(w[v] * x[v] for v in A)
    a = alpha_w(A, S, w)
    assert val > a
    return val, a


def wheel_point(rim, hub, adj):
    k = len(rim)
    A = set(rim) | {hub}
    x = {v: Fr(k - 1, 2 * k) for v in rim}; x[hub] = Fr(1, k)
    w = {v: 1 for v in rim}; w[hub] = (k - 1) // 2
    return check_point(A, adj, x, w)


def antihole_point(A, adj):
    S = sub(A, adj)
    om = max(len(K) for K in max_cliques(A, S))
    x = {v: Fr(1, om) for v in A}; w = {v: 1 for v in A}
    return check_point(A, adj, x, w)


def odd_antiholes(U, adj, k):
    """induced C̄_k (k odd >= 7) in G[U]: vertices with degree >= k-3 only"""
    pool = sorted(v for v in U if len(adj[v] & U) >= k - 3)
    out = []
    for S in itertools.combinations(pool, k):
        Ss = set(S)
        if any(len(adj[v] & Ss) != k - 3 for v in S): continue
        comp = {v: Ss - adj[v] - {v} for v in S}
        start = S[0]; prev, cur, n = None, start, 0
        while True:
            nxt = [z for z in comp[cur] if z != prev]
            prev, cur, n = cur, nxt[0], n + 1
            if cur == start: break
        if n == k: out.append(frozenset(S))
    return out


def claws(U, adj):
    c = 0
    for v in U:
        for a, b, d in itertools.combinations(sorted(adj[v] & U), 3):
            if b not in adj[a] and d not in adj[a] and d not in adj[b]:
                c += 1
    return c


def atoms(A, adj):
    """clique-cutset atoms of connected G[A] (minimal separators tried smallest clique first)"""
    A = set(A)
    S = sub(A, adj)
    cl = []
    def ext(K, cand):
        for i, v in enumerate(cand):
            K2 = K + [v]; cl.append(K2)
            ext(K2, [z for z in cand[i + 1:] if z in S[v]])
    ext([], sorted(A))
    for K in sorted(cl, key=len):
        rest = A - set(K)
        if not rest: continue
        comps = components(rest, {v: S[v] & rest for v in rest})
        if len(comps) > 1:
            res = []
            for c in comps: res += atoms(set(c) | set(K), adj)
            return res
    return [A]


def atom_status(A, adj, kmax_anti=9):
    S = sub(A, adj)
    H = [h for h in holes(A, S, len(A)) if len(h) % 2]
    anti = [a for k in range(7, min(len(A), kmax_anti) + 1, 2) for a in odd_antiholes(A, S, k)]
    if not H and not anti:
        return 'perfect', H, anti
    if len(H) == 1 and H[0] == set(A) and not anti:
        return 'odd-hole', H, anti
    return None, H, anti


def obstructions(U, adj, odd_holes, anti):
    """certified non-h-perfect induced subgraphs: odd wheels (hub adjacent to every vertex of an odd hole >= 5) and odd
    antiholes; each certified by an exact fractional point"""
    obs = []
    for Hs in odd_holes:
        if len(Hs) < 5: continue
        common = set.intersection(*(adj[v] & U for v in Hs))
        for hub in sorted(common):
            # order the rim as a cycle
            rim = [min(Hs)]
            while len(rim) < len(Hs):
                nxt = [z for z in adj[rim[-1]] & Hs if z not in rim]
                rim.append(min(nxt))
            wheel_point(rim, hub, adj)
            obs.append(('W%d' % len(Hs), frozenset(Hs) | {hub}))
    for a in anti:
        antihole_point(a, adj)
        obs.append(('C%dbar' % len(a), a))
    return obs


def hperfect_report(U, adj, kmax_count=13):
    """returns a dict of counts and the h-perfection verdict with deletion bounds"""
    U = set(U)
    E = sum(len(adj[v] & U) for v in U) // 2
    comps = [c for c in components(U, adj) if len(c) > 1]
    rep = dict(n=len(U), e=E, maxdeg=max((len(adj[v] & U) for v in U), default=0), comps=len(comps),
               bigcomp=max((len(c) for c in comps), default=0))
    hs = holes(U, adj, kmax_count)
    rep['holes'] = dict(sorted(Counter(len(h) for h in hs).items()))
    odd = [h for h in hs if len(h) % 2 and len(h) >= 5]
    anti = [a for k in (7, 9) for a in odd_antiholes(U, adj, k)]
    rep['antiholes'] = dict(sorted(Counter(len(a) for a in anti).items()))
    obs = obstructions(U, adj, odd, anti)
    rep['wheels_antiholes'] = dict(sorted(Counter(k for k, _ in obs).items()))
    rep['claws'] = claws(U, adj)
    kinds, bad = Counter(), []
    for c in comps:
        for A in atoms(c, adj):
            st, H, an = atom_status(A, adj)
            if st: kinds[st] += 1
            else: bad.append((sorted(A), dict(sorted(Counter(len(h) for h in H).items())), len(an)))
    rep['atoms_ok'] = dict(kinds)
    rep['atoms_open'] = [(len(A), hl, an) for A, hl, an in bad]
    # lower bound: disjoint certified obstructions
    used, lb = set(), 0
    for _, S in sorted(obs, key=lambda t: len(t[1])):
        if not (S & used): used |= S; lb += 1
    # upper bound: greedy deletion until every atom is perfect or an odd hole
    W = set(U); dele = []
    while True:
        badA = []
        for c in components(W, adj):
            if len(c) < 2: continue
            for A in atoms(c, adj):
                st, H, an = atom_status(A, adj)
                if not st: badA.append((A, H, an))
        if not badA: break
        A, H, an = badA[0]
        cnt = Counter(v for h in H for v in h); cnt.update(v for a in an for v in a)
        v = max(sorted(cnt), key=lambda z: cnt[z])
        W.discard(v); dele.append(v)
    rep['certified'] = 'h-perfect' if not bad else ('NOT h-perfect' if obs else 'undecided')
    rep['delete_lb'] = lb
    rep['delete_ub'] = len(dele)
    return rep
