#!/usr/bin/env python3
"""Erdős #530 (C_max) on line graphs L(H): the odd-set facets of H's matching polytope.

Standard library only; every verdict is exact (integers and Fractions).  See NOTES.md in this folder.

Subcommands
  gen      2-connected factor-critical H: all on 5 vertices (brute force over labelled graphs, up to
           isomorphism) and the named 7-vertex list; prints edge counts.
  facets   for every tested H and every odd set S with H[S] 2-connected and factor-critical: the inequality
           x(E(S)) <= (|S|-1)/2 is valid for all matchings and its tight matchings have affine rank m-1.
  rules    exact p at rational pi for >= N random generic weight vectors per H, for the maximum-matching rule
           (C_max) and the maximum-weight-matching rule (every-rule version, Lemma 1d of ../cmax/NOTES.md);
           checks every odd-set facet (and every star, as a control).  rc 1 and a witness on a violation.
  record   reproduces the n = 6 search record of L(C5 + chord) (../search/results/results_n6.jsonl) at all
           8 q from the distinct sampled maximum-matching rules.
  bern     whole-box certificate (Bernstein coefficients + exact de Casteljau bisection) of the full odd-set
           facet for every distinct sampled maximum-matching rule of the given H.
"""
import argparse
import itertools
import json
import os
import random
import sys
import time
from fractions import Fraction as Fr

if not __debug__:
    raise SystemExit("run without -O: the checks are assert statements")

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- graphs H (edge lists on 0..n-1)

def cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]


def norm(E):
    return tuple(sorted(tuple(sorted(e)) for e in E))


def canon(n, E):
    """Canonical form: least sorted relabelled edge tuple over all permutations (n <= 7)."""
    return min(norm([(p[u], p[v]) for u, v in E]) for p in itertools.permutations(range(n)))


def connected(n, E, removed=()):
    vs = [v for v in range(n) if v not in removed]
    if not vs:
        return True
    adj = {v: set() for v in vs}
    for u, v in E:
        if u in adj and v in adj:
            adj[u].add(v)
            adj[v].add(u)
    seen, stack = {vs[0]}, [vs[0]]
    while stack:
        for w in adj[stack.pop()] - seen:
            seen.add(w)
            stack.append(w)
    return len(seen) == len(vs)


def two_connected(n, E):
    return n >= 3 and connected(n, E) and all(connected(n, E, (v,)) for v in range(n))


def matchings(E):
    """All matchings of the edge list E, as bitmasks over edge indices."""
    m = len(E)
    out = []
    for M in range(1 << m):
        used = set()
        ok = True
        for i in range(m):
            if M >> i & 1:
                u, v = E[i]
                if u in used or v in used:
                    ok = False
                    break
                used.update((u, v))
        if ok:
            out.append(M)
    return out


def factor_critical(n, E):
    if n % 2 == 0:
        return False
    for v in range(n):
        Ev = [e for e in E if v not in e]
        if max((bin(M).count("1") for M in matchings(Ev)), default=0) != (n - 1) // 2:
            return False
    return True


def odd_sets(n, E):
    """Vertex sets S (bitmask), |S| odd >= 3, with H[S] 2-connected and factor-critical, and E(S) as edge mask."""
    out = []
    for S in range(1 << n):
        k = bin(S).count("1")
        if k < 3 or k % 2 == 0:
            continue
        vs = [v for v in range(n) if S >> v & 1]
        pos = {v: i for i, v in enumerate(vs)}
        sub = [(pos[u], pos[v]) for u, v in E if S >> u & 1 and S >> v & 1]
        if two_connected(k, sub) and factor_critical(k, sub):
            emask = sum(1 << i for i, (u, v) in enumerate(E) if S >> u & 1 and S >> v & 1)
            out.append((S, emask, (k - 1) // 2))
    return out


def stars(n, E):
    return [(v, sum(1 << i for i, e in enumerate(E) if v in e)) for v in range(n)]


def five_vertex_list():
    n = 5
    pairs = list(itertools.combinations(range(n), 2))
    seen = {}
    for mask in range(1 << len(pairs)):
        E = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
        if len(E) < 5 or not two_connected(n, E) or not factor_critical(n, E):
            continue
        seen.setdefault(canon(n, E), E)
    return sorted(seen, key=lambda c: (len(c), c))


def seven_vertex_list():
    """C7 with 1 or 2 chords (all types up to isomorphism) and the non-Hamiltonian theta graph θ(2,3,3)."""
    n = 7
    C = cycle(n)
    chords = [p for p in itertools.combinations(range(n), 2) if (p[1] - p[0]) % n not in (1, n - 1)]
    found = {}
    for k in (1, 2):
        for ch in itertools.combinations(chords, k):
            found.setdefault(canon(n, C + list(ch)), "C7+%d" % k)
    # theta(2,3,3): poles 0 and 1; paths 0-2-1, 0-3-4-1, 0-5-6-1  (cycles of length 5, 5, 6; no 7-cycle)
    theta = [(0, 2), (2, 1), (0, 3), (3, 4), (4, 1), (0, 5), (5, 6), (6, 1)]
    found.setdefault(canon(n, theta), "theta(2,3,3)")
    out = []
    for c, name in sorted(found.items(), key=lambda t: (len(t[0]), t[0])):
        assert two_connected(n, list(c)) and factor_critical(n, list(c)), c
        out.append((name, c))
    return out


def tested_graphs():
    gs = []
    for c in five_vertex_list():
        gs.append(("H5:m%d" % len(c), 5, list(c)))
    for name, c in seven_vertex_list():
        gs.append(("H7:%s:m%d" % (name, len(c)), 7, list(c)))
    # disambiguate names
    count = {}
    out = []
    for name, n, E in gs:
        count[name] = count.get(name, 0) + 1
        out.append(("%s#%d" % (name, count[name]), n, E))
    return out


def hamiltonian(n, E):
    es = set(norm(E))
    for p in itertools.permutations(range(1, n)):
        cyc = (0,) + p
        if all(tuple(sorted((cyc[i - 1], cyc[i]))) in es for i in range(n)):
            return True
    return False


# ---------------------------------------------------------------- rules

def nbr_masks(E):
    """N[e]: edges sharing an endpoint with e (e included) -- closed neighbourhoods in L(H)."""
    m = len(E)
    return [sum(1 << j for j in range(m) if set(E[i]) & set(E[j])) for i in range(m)]


def rule(E, N, a, maximum):
    """f[X] for every edge set X: the unique max-key matching in X, key = (|M|, a(M)) if maximum else a(M).
    Returns None on a tie (non-generic a)."""
    m = len(E)
    big = (sum(a) + 1) if maximum else 0
    key_w = [big + x for x in a]
    f = [0] * (1 << m)
    key = [0] * (1 << m)
    for X in range(1, 1 << m):
        b = X & -X
        e = b.bit_length() - 1
        L = X ^ b
        R = X & ~N[e]
        kl, kr = key[L], key[R] + key_w[e]
        if kl == kr:
            return None
        if kl > kr:
            f[X], key[X] = f[L], kl
        else:
            f[X], key[X] = f[R] | b, kr
    return f


def check_rule_brute(E, f, a, maximum, Ms):
    """Definition-level recheck: f[X] is the unique best matching inside X."""
    for X in range(1 << len(E)):
        cands = [M for M in Ms if M & ~X == 0]
        def k(M):
            w = sum(a[i] for i in range(len(E)) if M >> i & 1)
            return (bin(M).count("1"), w) if maximum else (w,)
        best = max(cands, key=k)
        assert f[X] == best and sum(1 for M in cands if k(M) == k(best)) == 1


def random_rule(E, N, rng, maximum):
    while True:
        a = [rng.randrange(1, 1 << 24) for _ in E]
        f = rule(E, N, a, maximum)
        if f is not None:
            return a, f


# ---------------------------------------------------------------- exact marginals and facet values

class Pi:
    """Rational retention vector with a common denominator d: pi_e = num[e]/d."""
    def __init__(self, name, fracs):
        self.name = name
        d = 1
        for x in fracs:
            d = d * x.denominator // __import__("math").gcd(d, x.denominator)
        self.d = d
        self.num = [int(x * d) for x in fracs]
        self.fracs = list(fracs)
        assert all(0 < x < 1 for x in fracs)
        m = len(fracs)
        self.homog = len(set(self.num)) == 1
        if self.homog:
            q, r = self.num[0], d - self.num[0]
            self.wk = [q ** k * r ** (m - k) for k in range(m + 1)]
        else:
            PX = [1] * (1 << m)
            for X in range(1 << m):
                w = 1
                for e in range(m):
                    w *= self.num[e] if X >> e & 1 else d - self.num[e]
                PX[X] = w
            self.PX = PX


def counts_by_size(f, m):
    cnt = [[0] * (m + 1) for _ in range(m)]
    for X in range(1 << m):
        s = f[X]
        k = bin(X).count("1")
        while s:
            b = s & -s
            cnt[b.bit_length() - 1][k] += 1
            s ^= b
    return cnt


def p_numerators(f, m, pi, cnt=None):
    """P_e with p_e = P_e / d^m exactly."""
    if pi.homog:
        cnt = cnt or counts_by_size(f, m)
        return [sum(c * w for c, w in zip(cnt[e], pi.wk)) for e in range(m)]
    P = [0] * m
    PX = pi.PX
    for X in range(1 << m):
        s = f[X]
        w = PX[X]
        while s:
            b = s & -s
            P[b.bit_length() - 1] += w
            s ^= b
    return P


def terms(P, m, pi):
    """p_e^2 / c_e = p_e^2 (2 - pi_e)/pi_e, exactly."""
    D = pi.d ** m
    return [Fr(P[e] * P[e] * (2 * pi.d - pi.num[e]), D * D * pi.num[e]) for e in range(m)]


def facet_value(t, emask):
    return sum((t[e] for e in range(len(t)) if emask >> e & 1), Fr(0))


def direct_p(E, f, pi):
    """Definition-level exact p_e = sum_X P(X) [e in f(X)] in Fractions (self-test)."""
    m = len(E)
    p = [Fr(0)] * m
    for X in range(1 << m):
        w = Fr(1)
        for e in range(m):
            w *= pi.fracs[e] if X >> e & 1 else 1 - pi.fracs[e]
        for e in range(m):
            if f[X] >> e & 1:
                p[e] += w
    return p


def pi_list(m, rng):
    out = [Pi("q=1/2", [Fr(1, 2)] * m), Pi("q=9/10", [Fr(9, 10)] * m), Pi("q=99/100", [Fr(99, 100)] * m),
           Pi("q=1/10", [Fr(1, 10)] * m)]
    out.append(Pi("random", [Fr(rng.randrange(1, 100), 100) for _ in range(m)]))
    out.append(Pi("random-near-1", [Fr(rng.randrange(90, 100), 100) for _ in range(m)]))
    return out


# ---------------------------------------------------------------- subcommands

def cmd_gen(args):
    five = five_vertex_list()
    by_m = {}
    for c in five:
        by_m[len(c)] = by_m.get(len(c), 0) + 1
    print("5 vertices: 2-connected factor-critical H up to isomorphism, by edge count:", dict(sorted(by_m.items())))
    print("  all Hamiltonian (C5 plus chords):", all(hamiltonian(5, list(c)) for c in five))
    for c in five:
        print("  m=%d edges=%s" % (len(c), list(c)))
    seven = seven_vertex_list()
    print("7 vertices, named list:", len(seven), "graphs")
    for name, c in seven:
        print("  %s m=%d hamiltonian=%s edges=%s" % (name, len(c), hamiltonian(7, list(c)), list(c)))
    return 0


def affine_rank(vecs):
    if not vecs:
        return -1
    base = vecs[0]
    rows = [[Fr(x - y) for x, y in zip(v, base)] for v in vecs[1:]]
    r = 0
    ncol = len(base)
    for col in range(ncol):
        piv = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col]:
                c = rows[i][col] / rows[r][col]
                rows[i] = [x - c * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def cmd_facets(args):
    total = 0
    for name, n, E in tested_graphs():
        m = len(E)
        Ms = matchings(E)
        odd = odd_sets(n, E)
        for S, em, b in odd:
            vals = [bin(M & em).count("1") for M in Ms]
            assert max(vals) == b, (name, S)
            tight = [[M >> i & 1 for i in range(m)] for M, v in zip(Ms, vals) if v == b]
            assert affine_rank(tight) == m - 1, (name, S)
            total += 1
        full = [o for o in odd if o[0] == (1 << n) - 1]
        assert len(full) == 1
        print("%-24s m=%2d matchings=%4d odd-set facets=%d (sizes %s) all valid and facet-defining" % (
            name, m, len(Ms), len(odd), sorted(bin(S).count("1") for S, _, _ in odd)))
    print("checked", total, "odd-set inequalities: valid, tight matchings of affine rank m-1")
    return 0


def cmd_rules(args):
    rng = random.Random(args.seed)
    worst_all = {}
    for name, n, E in tested_graphs():
        if args.only and args.only not in name:
            continue
        t0 = time.time()
        m = len(E)
        N = nbr_masks(E)
        Ms = matchings(E)
        odd = odd_sets(n, E)
        st = stars(n, E)
        pis = pi_list(m, rng)
        for maximum in (True, False):
            kind = "max-matching" if maximum else "max-weight"
            worst = {}
            distinct = set()
            for t in range(args.samples):
                a, f = random_rule(E, N, rng, maximum)
                distinct.add(bytes(x & 0xff for x in f) + bytes(x >> 8 for x in f))
                if t < 3:
                    check_rule_brute(E, f, a, maximum, Ms)
                if maximum:   # Lemma L3: at pi = 1 a maximum rule picks a maximum matching, k edges (H factor-critical)
                    assert bin(f[(1 << m) - 1]).count("1") == (n - 1) // 2, "tightness at pi = 1"
                cnt = counts_by_size(f, m)
                for pi in pis:
                    P = p_numerators(f, m, pi, cnt)
                    if t == 0:
                        dp = direct_p(E, f, pi)
                        assert all(Fr(P[e], pi.d ** m) == dp[e] for e in range(m)), "p self-test"
                    tt = terms(P, m, pi)
                    for S, em, b in odd:
                        val = facet_value(tt, em)
                        r = val / b
                        key = (pi.name, "S=%s" % bin(S)[2:].zfill(n)[::-1])
                        if key not in worst or r > worst[key][0]:
                            worst[key] = (r, a)
                        if val > b:
                            print("VIOLATION", name, kind, "a=%s" % a, "pi=%s" % [str(x) for x in pi.fracs],
                                  "S=%s" % S, "value=%s > %d" % (val, b))
                            return 1
                    for v, em in st:
                        assert facet_value(tt, em) <= 1, "star control"
            full = "S=" + "1" * n
            line = " ".join("%s:%.6f" % (pn, float(worst[(pn, full)][0])) for pn in [p.name for p in pis])
            print("%-24s %-12s rules=%d distinct=%d full odd set, max ratio: %s" % (
                name, kind, args.samples, len(distinct), line))
            mx = max(worst.values(), key=lambda t: t[0])
            print("    max ratio over all %d odd-set facets and %d pi: %s = %.9f" % (
                len(odd), len(pis), mx[0], float(mx[0])))
            worst_all[(name, kind)] = mx[0]
        print("    seconds=%.1f" % (time.time() - t0), flush=True)
    print("no violation; overall max ratio %.9f" % float(max(worst_all.values())))
    return 0


QS = ["1/20", "1/10", "1/5", "1/3", "1/2", "2/3", "4/5", "9/10"]


def line_graph_adj(E):
    m = len(E)
    return tuple(sum(1 << j for j in range(m) if j != i and set(E[i]) & set(E[j])) for i in range(m))


def cmd_record(args):
    sys.path.insert(0, os.path.join(HERE, "..", "search"))
    import graphs as Gr
    rng = random.Random(args.seed)
    E = cycle(5) + [(0, 2)]
    n, m = 5, len(E)
    adj = line_graph_adj(E)
    c = Gr.canon(adj)
    rec = None
    for line in open(os.path.join(HERE, "..", "search", "results", "results_n6.jsonl")):
        r = json.loads(line)
        if Gr.canon(tuple(r["adj"])) == c:
            rec = r
    assert rec is not None and "worst" in rec, "L(C5+chord) record not found"
    N = nbr_masks(E)
    rules = {}
    for _ in range(args.samples):
        a, f = random_rule(E, N, rng, True)
        rules.setdefault(tuple(f), a)
    print("L(C5+chord): canonical record found; %d distinct maximum-matching rules from %d samples" % (
        len(rules), args.samples))
    # facets of the matching polytope = STAB(L(H)): stars (cliques), triangles (cliques), odd sets.
    facets = [(em, 1) for _, em in stars(n, E)] + [(em, b) for _, em, b in odd_sets(n, E)]
    ok = True
    for qs in QS:
        q = Fr(qs)
        pi = Pi("q=" + qs, [q] * m)
        best = Fr(0)
        for f in rules:
            tt = terms(p_numerators(list(f), m, pi), m, pi)
            best = max(best, max(facet_value(tt, em) / b for em, b in facets))
        diff = abs(float(best) - rec["worst"][qs])
        ok &= diff < 2e-9
        print("q=%-5s exact worst=%.9f  search record=%.9f  |diff|=%.1e" % (qs, float(best), rec["worst"][qs], diff))
    assert ok, "record not reproduced"
    print("search record reproduced at all 8 q")
    return 0


# ---------------------------------------------------------------- whole-box Bernstein certificate

def bern_coeffs(f, m, emask, b, bden=1):
    """Integer numerators of the Bernstein coefficients of b/bden - sum_{e in emask} rho_e gamma_e^2 on [0,1]^m,
    degree 2 per variable, index e in {0,1,2}^m (little-endian base 3), common denominator bden * 2^m.
    Coefficient = b - 2^{-|D|} sum_{splits} |R ∩ emask ∩ pv(X) ∩ pv(X')| (../cmax/NOTES.md §2 Remark)."""
    size = 1 << m
    full = size - 1
    pv = [0] * size
    for Y in range(size):
        s = 0
        for e in range(m):
            if f[Y | (1 << e)] >> e & 1:
                s |= 1 << e
        pv[Y] = s
    out = [0] * (3 ** m)
    for idx in range(3 ** m):
        I = D = 0
        x = idx
        for e in range(m):
            d = x % 3
            x //= 3
            if d == 2:
                I |= 1 << e
            elif d == 1:
                D |= 1 << e
        R = (I | D) & emask
        tot = 0
        S = D
        while True:            # all subsets S of D
            tot += bin(R & pv[I | S] & pv[I | (D ^ S)]).count("1")
            if S == 0:
                break
            S = (S - 1) & D
        nd = bin(D).count("1")
        out[idx] = b * size - bden * tot * (size >> nd)
    return out


def certify(coeffs, m, depth_cap=60):
    """Exact de Casteljau bisection. Returns (number of bisections, None) or (count, negative corner info)."""
    stack = [(coeffs, (0,) * m)]
    cuts = 0
    pw = [3 ** i for i in range(m)]
    corner_idx = [idx for idx in range(3 ** m) if all((idx // pw[i]) % 3 != 1 for i in range(m))]
    while stack:
        c, depth = stack.pop()
        mn = min(c)
        if mn >= 0:
            continue
        if min(c[i] for i in corner_idx) < 0:
            return cuts, "negative corner coefficient (a genuine violation at a box corner)"
        assert sum(depth) < depth_cap, "bisection depth cap"
        idx = c.index(mn)
        # split the widest (least-split) axis among those where the most negative coefficient has degree 1
        axis = min((i for i in range(m) if (idx // pw[i]) % 3 == 1), key=lambda i: depth[i])
        L = list(c)
        Rr = list(c)
        p = pw[axis]
        for base in range(3 ** m):
            if (base // p) % 3 != 0:
                continue
            A, B, C = c[base], c[base + p], c[base + 2 * p]
            mid = A + 2 * B + C
            L[base], L[base + p], L[base + 2 * p] = 4 * A, 2 * (A + B), mid
            Rr[base], Rr[base + p], Rr[base + 2 * p] = mid, 2 * (B + C), 4 * C
        nd = depth[:axis] + (depth[axis] + 1,) + depth[axis + 1:]
        stack.append((L, nd))
        stack.append((Rr, nd))
        cuts += 1
    return cuts, None


def bern_eval(coeffs, m, x):
    """Evaluate the tensor Bernstein form (denominator ignored) at a rational point x."""
    vals = list(map(Fr, coeffs))
    for i in range(m):   # contract axis i (the fastest-varying remaining axis)
        t = x[i]
        B = (1 - t) ** 2, 2 * t * (1 - t), t * t
        vals = [B[0] * vals[3 * j] + B[1] * vals[3 * j + 1] + B[2] * vals[3 * j + 2] for j in range(len(vals) // 3)]
    return vals[0]


def cmd_bern(args):
    rng = random.Random(args.seed)
    graphs = [g for g in tested_graphs() if g[0] == args.only] or [g for g in tested_graphs() if args.only in g[0]]
    assert graphs, "no graph matches --only"
    for name, n, E in graphs:
        t0 = time.time()
        m = len(E)
        N = nbr_masks(E)
        # every odd-set facet with |S| >= 5 (|S| = 3 is a triangle, a clique of L(H): proved for every rule)
        sets = [o for o in odd_sets(n, E) if 2 * o[2] + 1 >= 5]
        if not args.all_sets:
            sets = [o for o in sets if o[0] == (1 << n) - 1]
        rules = {}
        for _ in range(args.samples):
            a, f = random_rule(E, N, rng, not args.weight)
            rules.setdefault(tuple(f), a)
        for S, em, b in sets:
            hist = {}
            for t, f in enumerate(rules):
                bnum, bden = (10 * b - 1, 10) if args.neg else (b, 1)
                co = bern_coeffs(f, m, em, bnum, bden)
                if t < 2:   # self-test: Bernstein form = b - sum rho gamma^2 at a rational interior point
                    x = [Fr(rng.randrange(1, 50), 50) for _ in range(m)]
                    pi = Pi("x", x)
                    tt = terms(p_numerators(list(f), m, pi), m, pi)
                    assert bern_eval(co, m, x) / (bden << m) == Fr(bnum, bden) - facet_value(tt, em), "Bernstein self-test"
                cuts, bad = certify(co, m)
                if bad:
                    if args.neg:
                        print("negative control: bound %s - 1/10 fails as expected:" % b, name, bad)
                        return 0
                    print("NOT CERTIFIED", name, "S=%s" % bin(S)[2:].zfill(n)[::-1], "a=%s" % rules[f], bad)
                    return 1
                hist[cuts] = hist.get(cuts, 0) + 1
            assert not args.neg, "negative control was certified: the check is broken"
            print("%-24s %s rules (distinct, from %d samples)=%d: S=%s x(E(S)) <= %d certified on the whole box; "
                  "bisections per rule %s; seconds=%.1f" % (name, "max-weight" if args.weight else "max-matching",
                                                           args.samples, len(rules), bin(S)[2:].zfill(n)[::-1], b,
                                                           dict(sorted(hist.items())), time.time() - t0), flush=True)
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["gen", "facets", "rules", "record", "bern"])
    ap.add_argument("--samples", type=int, default=1000)
    ap.add_argument("--seed", type=int, default=530)
    ap.add_argument("--only", default="", help="graph name (exact), else substring of the graph name")
    ap.add_argument("--weight", action="store_true", help="bern: max-weight (every-rule) instead of max-matching")
    ap.add_argument("--all-sets", action="store_true", help="bern: every odd set S with |S| >= 5, not only S = V(H)")
    ap.add_argument("--neg", action="store_true", help="bern: negative control, bound (|S|-1)/2 - 1/10")
    args = ap.parse_args()
    rc = {"gen": cmd_gen, "facets": cmd_facets, "rules": cmd_rules, "record": cmd_record, "bern": cmd_bern}[args.cmd](args)
    print("command: %s  rc=%d" % (" ".join(sys.argv), rc))
    return rc


if __name__ == "__main__":
    sys.exit(main())
