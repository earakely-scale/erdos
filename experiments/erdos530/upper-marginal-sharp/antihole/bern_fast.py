"""Exact Bernstein check of  sum_v w_v rho_v gamma_v^2 <= K  on a named graph (graphs.py), the same inequality, rule
file and verdicts as bern_check_g.py (t-656776cb65), but fast enough for thousands of rules.
Full box [0,1]^n: the Bernstein coefficients of P = K - sum_v w_v rho_v gamma_v^2 (degree <= 2 in each variable)
are computed in exact integer arithmetic from the split-average identity (../cmax/NOTES.md §2; derivation in NOTES.md §2):
    P[e] = 2^-|ones(e)| * sum over splits B of ones(e) of ( K - sum_{v: e_v >= 1} w_v [v in f(X+v)] [v in f(X'+v)] ),
    X = twos(e) + B,  X' = twos(e) + (ones(e) - B).
A rule whose coefficients are all >= 0 is verified on the whole box (P >= 0 there). For the other rules the
coefficients are turned into Fractions and the box is bisected (de Casteljau) exactly as in bern_check_g.py,
until every sub-box has all coefficients >= 0; a negative coefficient at a box corner is a genuine violation.
Self-tests: for every 50th rule, the coefficients equal those of bern_check_g.py's construction (--crosscheck)
and the Bernstein form at 2 random rational points equals a direct exact evaluation of P.
For n <= 7, --dyadic uses common integer denominators and cross-checks the first, middle and last classes.
Usage: python3 bern_fast.py A7 rules_A7.json [K, e.g. 19/10 for the negative control] [--crosscheck]"""
import sys, os, itertools, json, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from math import comb
import numpy as np
from graphs import graph, extra_ineqs
if not __debug__: raise RuntimeError("run with assertions enabled")
import argparse
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('name')
ap.add_argument('rules')
ap.add_argument('bound', type=Fr, nargs='?')
ap.add_argument('--crosscheck', action='store_true')
ap.add_argument('--dyadic', action='store_true', help='use common integer denominators for n <= 7')
args = ap.parse_args()
cross = args.crosscheck
name = args.name
n, adj, I, alpha, _ = graph(name)
wts, k = extra_ineqs(name)[-1]; assert all(x >= 0 for x in wts)
k = args.bound if args.bound is not None else Fr(k)
rules = [tuple(f) for f in json.load(open(args.rules))]
assert all(len(f) == 1 << n for f in rules)
for f in rules:   # every rule picks a maximal independent subset of X
    for X in range(1 << n):
        S = f[X]; assert S & ~X == 0 and S in I
        assert all(adj[u] & S for u in range(n) if X >> u & 1 and not S >> u & 1), "not maximal"
print('graph', name, 'n', n, 'weights', wts, 'K', k, 'rules', len(rules), flush=True)
# ---- index arrays for all (e, split) pairs: 4^n of them ----
E = list(itertools.product(range(3), repeat=n))          # e as tuple, axis u = variable u
eid, Xs, Xps, act = [], [], [], []
for t, e in enumerate(E):
    ones = [u for u in range(n) if e[u] == 1]; both = sum(1 << u for u in range(n) if e[u] == 2)
    for bits in itertools.product((0, 1), repeat=len(ones)):
        eid.append(t)
        Xs.append(both | sum(1 << u for b, u in zip(bits, ones) if b))
        Xps.append(both | sum(1 << u for b, u in zip(bits, ones) if not b))
eid = np.array(eid); Xs = np.array(Xs); Xps = np.array(Xps)
ACT = np.array([[1 if E[t][v] >= 1 else 0 for t in eid] for v in range(n)], dtype=np.int64)   # e_v >= 1
NONES = np.array([sum(1 for x in e if x == 1) for e in E])
q = k.denominator; kq = k.numerator                     # work with q * P * 2^n (integers)
W = [int(w) for w in wts]; assert all(Fr(w) == x for w, x in zip(W, wts))
def coeffs_int(f):
    """q * 2^|ones(e)| * P[e] for every e, as int64 (exact)."""
    farr = np.array(f, dtype=np.int64)
    dtype = np.int64 if (abs(kq) + q * sum(W)) * (1 << n) < (1 << 62) else object
    T = np.zeros(len(eid), dtype=dtype)
    for v in range(n):
        g = (farr[np.arange(1 << n) | (1 << v)] >> v) & 1            # g[Y] = [v in f(Y + v)]
        T += W[v] * ((g[Xs] & g[Xps]) * ACT[v]).astype(dtype, copy=False)
    counts = 1 << NONES
    return counts.astype(dtype, copy=False) * kq - q * np.add.reduceat(T, np.cumsum(counts) - counts)
assert (np.bincount(eid) == 2 ** NONES).all()
def to_frac(S):
    P = np.empty((3,) * n, dtype=object)
    for t, e in enumerate(E): P[e] = Fr(int(S[t]), q * 2 ** int(NONES[t]))
    return P
# ---- de Casteljau bisection, as bern_check_g.py ----
def split(arr, axis):
    def s(i):
        sl = [slice(None)] * arr.ndim; sl[axis] = i; return arr[tuple(sl)]
    b0, b1, b2 = s(0), s(1), s(2)
    m01 = (b0 + b1) * Fr(1, 2); m12 = (b1 + b2) * Fr(1, 2); m = (m01 + m12) * Fr(1, 2)
    return np.stack([b0, m01, m], axis=axis), np.stack([m, m12, b2], axis=axis)
def verify(P, maxdepth=40):
    stack = [(P, 0, 0)]; boxes = 0; deep = 0
    while stack:
        arr, depth, ax = stack.pop(); boxes += 1
        if min(arr.flat) >= 0: continue
        if min(arr[c] for c in itertools.product((0, 2), repeat=n)) < 0: return False, boxes, 'corner violation'
        if depth >= maxdepth: return None, boxes, 'depth cap'
        deep = max(deep, depth + 1)
        L, R = split(arr, ax)
        stack.append((L, depth + 1, (ax + 1) % n)); stack.append((R, depth + 1, (ax + 1) % n))
    return True, boxes, deep
# ---- self-test helpers ----
def direct(f, pi):
    tot = Fr(0)
    for v in range(n):
        g = Fr(0)
        for Y in range(1 << n):
            if Y >> v & 1: continue
            pr = Fr(1)
            for u in range(n):
                if u != v: pr *= pi[u] if Y >> u & 1 else 1 - pi[u]
            if f[Y | 1 << v] >> v & 1: g += pr
        tot += wts[v] * pi[v] * (2 - pi[v]) * g * g
    return k - tot
def bern_eval(P, pi):
    tot = Fr(0)
    for e in E:
        b = P[e]
        for u in range(n): b *= comb(2, e[u]) * pi[u] ** e[u] * (1 - pi[u]) ** (2 - e[u])
        tot += b
    return tot
def poly_P_ref(f):
    """bern_check_g.py's own construction (tensor products of degree-1 forms), for --crosscheck."""
    tot = None
    for v in range(n):
        out = np.empty([3 if u != v else 1 for u in range(n)], dtype=object)
        for e in itertools.product(*[range(3) if u != v else range(1) for u in range(n)]):
            ones = [u for u in range(n) if u != v and e[u] == 1]; acc = Fr(0)
            for bits in itertools.product((0, 1), repeat=len(ones)):
                Y = sum(1 << u for u in range(n) if u != v and e[u] == 2) | sum(1 << u for b, u in zip(bits, ones) if b)
                Yp = sum(1 << u for u in range(n) if u != v and e[u] == 2) | sum(1 << u for b, u in zip(bits, ones) if not b)
                acc += (f[Y | 1 << v] >> v & 1) * (f[Yp | 1 << v] >> v & 1)
            out[e] = acc * Fr(1, 2 ** len(ones))
        shp = [1] * n; shp[v] = 3
        term = out * np.array([Fr(0), Fr(1), Fr(1)], dtype=object).reshape(shp) * wts[v]
        tot = term if tot is None else tot + term
    return np.full((3,) * n, k, dtype=object) - tot
if args.dyadic:
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from exact7.bernstein import certify_rules
    def crosscheck(f, coeff, denom):
        P = to_frac(coeffs_int(f))
        assert (P * denom == coeff).all(), "dyadic split coefficients disagree"
        if cross:
            assert (P == poly_P_ref(f)).all(), "tensor-product coefficients disagree"
        pi = [Fr(v + 1, n + 1) for v in range(n)]
        assert bern_eval(P, pi) == direct(f, pi), "direct rational evaluation disagrees"
    def check_corner(f, pi, slack):
        from exact7.cones import rule_witness
        assert direct(f, pi) == slack < 0
        print(f"generic weights a={rule_witness(adj, f)}")
    ok = certify_rules(n, wts, k, rules, Xs, Xps, eid, NONES, crosscheck, check_corner)
    print('ALL VERIFIED' if ok else 'NOT ALL VERIFIED')
    sys.exit(0 if ok else 1)

random.seed(7)
ok_all = True; nosplit = 0; hist = {}
for t, f in enumerate(rules):
    S = coeffs_int(f)
    if t % 50 == 0:
        P = to_frac(S)
        if cross: assert (P == poly_P_ref(f)).all(), "coefficients differ from bern_check_g.py's construction"
        for _ in range(2):
            pi = [Fr(random.randint(0, 20), 20) for _ in range(n)]
            assert bern_eval(P, pi) == direct(f, pi), "Bernstein self-test failed"
    if S.min() >= 0:
        nosplit += 1; res, boxes, info = True, 1, 0
    else:
        res, boxes, info = verify(to_frac(S))
        print('rule', t, 'result', res, 'boxes', boxes, 'maxdepth', info, flush=True)
    hist[boxes] = hist.get(boxes, 0) + 1
    if res is not True: ok_all = False
print('self-tests passed (every 50th rule%s)' % (', coefficients cross-checked against bern_check_g.py' if cross else ''))
print('rules verified with no split', nosplit, '; boxes per rule histogram', dict(sorted(hist.items())))
print('ALL VERIFIED' if ok_all else 'NOT ALL VERIFIED')
sys.exit(0 if ok_all else 1)
