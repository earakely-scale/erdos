#!/usr/bin/env python3
"""Exact s* of the random-side conflict repair (NOTES.md §6, conf_repair.py) on K_{a,b} with pi == q.

Parts P (size a) and Q (size b).  The rule f takes the larger retained side; on a tie (|X∩P| = |X∩Q|)
it takes the tie side, P ('a') or Q ('b').  For v in P write i0 = |X∩P - v|, j = |X∩Q|, and the same
with primes for X'.  Then (conf_bipartite.md §1):
  * v ∈ f(X_{-v}+v)  iff  i0 >= j - tP              (tP = 1 if ties go to P, else 0; tQ = 1 - tP),
    so v ∈ K iff i0 >= j - tP and i0' >= j' - tP, whatever v's own type (x, x') ∈ {0,1}².
  * a Q-vertex w of type (y, y') is in K iff j - y >= i - tQ and j' - y' >= i' - tQ (i = i0 + x).
  * G[K∩R] is complete bipartite between its P- and Q-parts, so v ∈ K∩R gets weight 1/2 in J_conf
    if K∩R∩Q ≠ ∅ and weight 1 otherwise.  P(K∩R∩Q ≠ ∅ | i, j, i', j') depends on the overlap
    n11 = |X∩X'∩Q| only through P(n11 = j) = C(j',j)/C(b,j) (j <= j') and its mirror.
Everything is summed over binomial counts, O(a + b + b²) per vertex type.  Number type: Fraction (exact,
default) or float (--float, for the large tables; labelled [numerical] in the log).

s* = max_{μ∈[0,1]} min_v (μ P(v∈f(X)) + (1-μ) P(v∈J_conf)) / (ρ γ_v²), ρ = q(2-q), computed exactly as the
max of the min of two lines (μ = 0, 1, or their crossing).

Poisson limit (q -> 0, aq -> la, bq -> lb): the same sums with Poisson laws, types (1,0),(0,1) only and
n11 = 0; then P(v∈f)/(ργ²) -> 1/(2γ) and P(v∈J_conf)/(ργ²) -> E10/γ², E10 as in poisson_side.

Commands (all print to stdout; the committed log is logs/conf_bipartite.log from run_conf_bipartite.sh):
  crosscheck            exact formula vs conf_repair.pconf/gammas/best_s (numpy) and a stdlib brute force
  point A B Q TIE       exact s* at one point (Q a fraction like 1/5, TIE a|b); --brute rechecks by pairs
  table Q AMAX STEP     s*(a,b,q) for a,b in STEP..AMAX (float unless --exact), both tie rules
  poisson LMAX STEP     Poisson-limit s*(la, lb) on a grid (float, truncated Poisson tails)
"""
import argparse, math, sys
from fractions import Fraction


def binom_pmf(n, q, exact):
    if exact:
        return [math.comb(n, k) * q ** k * (1 - q) ** (n - k) for k in range(n + 1)]
    lq, l1 = math.log(q), math.log1p(-q)
    out = [math.exp(math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1) + k * lq + (n - k) * l1)
           for k in range(n + 1)]
    # float mode only: drop the upper tail beyond the last k with pmf >= 1e-22 (past the mode the pmf decays
    # geometrically, so the dropped mass is < 1e-19 for n <= 10^3); the pmf is unimodal.
    mode = int((n + 1) * q)
    last = max([k for k in range(n + 1) if out[k] >= 1e-22] + [mode])
    return out[:last + 1]


def poisson_pmf(lam, N):
    out, p = [], math.exp(-lam)
    for k in range(N + 1):
        out.append(p); p = p * lam / (k + 1)
    return out


def prefix(p):
    pre = [0 * p[0]] if p else [0]
    for x in p: pre.append(pre[-1] + x)
    return pre


def rng_sum(pre, lo, hi):
    """sum of p[k] for lo <= k <= hi (clipped to the support)."""
    lo = max(lo, 0); hi = min(hi, len(pre) - 2)
    return pre[hi + 1] - pre[lo] if lo <= hi else 0 * pre[0]


def F(pre, j, x, tP, tQ):
    """[F_x(j,0), F_x(j,1), F_x(j,2)]: mass of i0 with i0 >= j - tP (v ∈ f(X_{-v}+v)) split by the state of
    i = i0 + x for the Q-side: 2 iff i <= j-1+tQ (cond_Q(j-1,i)), 1 iff i == j+tQ, 0 iff i > j+tQ."""
    lo = j - tP
    s2 = rng_sum(pre, lo, j - 1 + tQ - x)
    s1 = rng_sum(pre, max(lo, j + tQ - x), j + tQ - x)
    s0 = rng_sum(pre, max(lo, j + tQ - x + 1), 10 ** 9)
    return [s0, s1, s2]


def conf_core(pA, pB, types, tP, tQ, overlap):
    """sum over types (x,x',weight) of weight * E[ [v∈K] (1 - H/2) ].  overlap(j,jp) = P(n11 = j | j <= jp)
    (P(X∩Q ⊆ X'∩Q)); for the Poisson limit it is [j == 0]."""
    pre = prefix(pA)
    nb = len(pB)
    tot = 0 * pA[0]
    for (x, xp, wt) in types:
        u = [[pB[j] * f for f in F(pre, j, x, tP, tQ)] for j in range(nb)]     # u[j][s]
        v = [[pB[j] * f for f in F(pre, j, xp, tP, tQ)] for j in range(nb)]
        U = [sum(u[j][s] for j in range(nb)) for s in range(3)]
        V = [sum(v[j][s] for j in range(nb)) for s in range(3)]
        base = sum(U[s] * V[t] for s in range(3) for t in range(3))
        # H = 1 - [j=j'=0] on (2,2); H = 1 - P(n10 = 0) on (2,1); H = 1 - P(n01 = 0) on (1,2); else 0.
        T21 = sum(u[j][2] * v[jp][1] * overlap(j, jp) for j in range(nb) for jp in range(j, nb))
        T12 = sum(v[jp][2] * u[j][1] * overlap(jp, j) for jp in range(nb) for j in range(jp, nb))
        Hsum = (U[2] * V[2] - u[0][2] * v[0][2]) + (U[2] * V[1] - T21) + (U[1] * V[2] - T12)
        tot += wt * (base - Hsum / 2)
    return tot


def side(a, b, q, tie_to_P, exact):
    """(gamma, P(v∈f(X)), P(v∈J_conf)) for v in the part P of size a, the other part Q of size b."""
    tP = 1 if tie_to_P else 0; tQ = 1 - tP
    pA = binom_pmf(a - 1, q, exact); pB = binom_pmf(b, q, exact)
    pre = prefix(pA)
    gamma = sum(pB[j] * rng_sum(pre, j - tP, 10 ** 9) for j in range(len(pB)))
    types = [(1, 1, q * q), (1, 0, q * (1 - q)), (0, 1, (1 - q) * q)]
    if exact:
        ov = lambda j, jp: Fraction(math.comb(jp, j), math.comb(b, j))
    else:
        lf = [math.lgamma(k + 1) for k in range(b + 1)]
        ov = lambda j, jp: math.exp(lf[jp] - lf[jp - j] - lf[j] - (lf[b] - lf[b - j] - lf[j]))
    pc = conf_core(pA, pB, types, tP, tQ, ov)
    return gamma, q * gamma, pc


def sstar(lines):
    """max over mu in [0,1] of min over (alpha, beta) of mu*alpha + (1-mu)*beta; returns (s, mu)."""
    cands = [0 * lines[0][0], 0 * lines[0][0] + 1]
    for i in range(len(lines)):
        for k in range(i + 1, len(lines)):
            (a1, b1), (a2, b2) = lines[i], lines[k]
            d = (a1 - b1) - (a2 - b2)
            if d != 0:
                mu = (b2 - b1) / d
                if 0 <= mu <= 1: cands.append(mu)
    best = None
    for mu in cands:
        val = min(mu * al + (1 - mu) * be for al, be in lines)
        if best is None or val > best[0]: best = (val, mu)
    return best


def kab(a, b, q, tie, exact=True):
    """All quantities for K_{a,b}: returns dict with gammas, ratios and s*."""
    rho = q * (2 - q)
    gP, fP, cP = side(a, b, q, tie == 'a', exact)
    gQ, fQ, cQ = side(b, a, q, tie == 'b', exact)
    assert gP > 0 and gQ > 0, 'gamma underflow (float mode): use smaller a, b or --exact'
    lines = [(fP / (rho * gP * gP), cP / (rho * gP * gP)), (fQ / (rho * gQ * gQ), cQ / (rho * gQ * gQ))]
    s, mu = sstar(lines)
    return dict(gP=gP, gQ=gQ, cP=cP, cQ=cQ, lines=lines, s=s, mu=mu)


def poisson_side(la, lb, tie_to_P, N):
    tP = 1 if tie_to_P else 0; tQ = 1 - tP
    pA, pB = poisson_pmf(la, N), poisson_pmf(lb, N)
    pre = prefix(pA)
    gamma = sum(pB[j] * rng_sum(pre, j - tP, 10 ** 9) for j in range(N + 1))
    E = conf_core(pA, pB, [(1, 0, 1.0), (0, 1, 1.0)], tP, tQ, lambda j, jp: 1.0 if j == 0 else 0.0)
    return gamma, 1 / (2 * gamma), E / (2 * gamma * gamma)


def poisson_s(la, lb, tie, N=None):
    if N is None: N = int(max(la, lb) + 14 * math.sqrt(max(la, lb)) + 40)
    gP, aP, bP = poisson_side(la, lb, tie == 'a', N)
    gQ, aQ, bQ = poisson_side(lb, la, tie == 'b', N)
    s, mu = sstar([(aP, bP), (aQ, bQ)])
    return s, mu, gP, gQ, (aP, bP), (aQ, bQ)


# ---------------------------------------------------------------- independent checks
def kab_rule(a, b, tie):
    n = a + b; Pm = (1 << a) - 1; Qm = ((1 << n) - 1) ^ Pm
    f = {}
    for X in range(1 << n):
        i, j = bin(X & Pm).count('1'), bin(X & Qm).count('1')
        f[X] = X & Pm if (i > j or (i == j and tie == 'a')) else X & Qm
    adj = [Qm if v < a else Pm for v in range(n)]
    return n, adj, f


def brute(a, b, q, tie):
    """stdlib Fraction enumeration of all pairs (X, X') straight from the definitions (§6 of NOTES.md)."""
    n, adj, f = kab_rule(a, b, tie)
    N = 1 << n
    PX = [q ** bin(X).count('1') * (1 - q) ** (n - bin(X).count('1')) for X in range(N)]
    g = [sum(PX[X] / q for X in range(N) if X >> v & 1 and f[X] >> v & 1) for v in range(n)]  # P(v∈f(X_{-v}+v))
    inK = [sum(1 << v for v in range(n) if f[X | 1 << v] >> v & 1) for X in range(N)]
    P = [Fraction(0)] * n
    for X in range(N):
        for Xp in range(N):
            KR = inK[X] & inK[Xp] & (X | Xp)
            if not KR: continue
            pr = PX[X] * PX[Xp]
            seen = 0
            for v in range(n):
                if not (KR >> v & 1) or seen >> v & 1: continue
                comp, stack = 1 << v, [v]
                while stack:
                    u = stack.pop(); nb = adj[u] & KR & ~comp
                    for x in range(n):
                        if nb >> x & 1: comp |= 1 << x; stack.append(x)
                seen |= comp
                wt = 1 if comp == 1 << v else Fraction(1, 2)
                for x in range(n):
                    if comp >> x & 1: P[x] += pr * wt
    return g, P


def crosscheck(qs, maxn, brute_max):
    sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
    from conf_repair import pconf, best_s          # numpy, accepted code
    from maxrule_lp import gammas
    worst_g = worst_c = 0.0; nchk = 0; bad = 0
    for n in range(2, maxn + 1):
        for a in range(1, n):
            b = n - a
            for q in qs:
                for tie in 'ab':
                    R = kab(a, b, q, tie, exact=True)
                    nn, adj, f = kab_rule(a, b, tie)
                    pi = [float(q)] * nn
                    g = gammas(nn, f, pi); Pc = pconf(nn, adj, f, pi)
                    dg = max(abs(float(R['gP']) - g[v]) for v in range(a))
                    dg = max(dg, max(abs(float(R['gQ']) - g[v]) for v in range(a, nn)))
                    dc = max(abs(float(R['cP']) - Pc[v]) for v in range(a))
                    dc = max(dc, max(abs(float(R['cQ']) - Pc[v]) for v in range(a, nn)))
                    sg, lam = best_s(nn, f, pi, Pc)
                    ok = dg < 1e-12 and dc < 1e-12 and float(R['s']) >= sg - 1e-12 and float(R['s']) - sg <= 0.01
                    br = ''
                    if n <= brute_max:
                        gb, Pb = brute(a, b, q, tie)
                        eq = all(gb[v] == (R['gP'] if v < a else R['gQ']) for v in range(nn)) and \
                            all(Pb[v] == (R['cP'] if v < a else R['cQ']) for v in range(nn))
                        br = ' brute=' + ('EQUAL' if eq else 'DIFF')
                        ok = ok and eq
                    worst_g, worst_c = max(worst_g, dg), max(worst_c, dc); nchk += 1; bad += not ok
                    print(f'K_{a},{b} q={q} tie={tie}: |dgamma|={dg:.1e} |dPconf|={dc:.1e} s*={float(R["s"]):.6f} '
                          f'grid201={sg:.6f} (diff {float(R["s"]) - sg:.1e}){br} {"OK" if ok else "FAIL"}')
    print(f'crosscheck: {nchk} cases, max |dgamma| {worst_g:.1e}, max |dPconf| {worst_c:.1e}, failures {bad}')
    return bad == 0


def main():
    if not __debug__:
        raise SystemExit('run with assertions enabled (no -O)')
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='cmd', required=True)
    c = sub.add_parser('crosscheck'); c.add_argument('--maxn', type=int, default=8)
    c.add_argument('--brute-max', type=int, default=6); c.add_argument('--q', nargs='+', default=['1/2', '1/5', '3/10'])
    p = sub.add_parser('point'); p.add_argument('a', type=int); p.add_argument('b', type=int)
    p.add_argument('q'); p.add_argument('tie', choices='ab'); p.add_argument('--brute', action='store_true')
    t = sub.add_parser('table'); t.add_argument('q'); t.add_argument('amax', type=int); t.add_argument('step', type=int)
    t.add_argument('--exact', action='store_true'); t.add_argument('--amin', type=int, default=None)
    o = sub.add_parser('poisson')
    for nm in ('la_min', 'la_max', 'la_step', 'lb_min', 'lb_max', 'lb_step'): o.add_argument(nm, type=float)
    o.add_argument('--quiet', action='store_true')
    st = sub.add_parser('star'); st.add_argument('q'); st.add_argument('bmax', type=int)
    sl = sub.add_parser('starlimit')
    args = ap.parse_args()
    if args.cmd in ('point', 'table'):
        q = Fraction(args.q)
        if not 0 < q < 1: ap.error('q must be in (0,1)')
    if args.cmd == 'crosscheck':
        qs = [Fraction(x) for x in args.q]
        if any(not 0 < x < 1 for x in qs): ap.error('q must be in (0,1)')
        if args.brute_max > 10: ap.error('--brute-max at most 10')
        sys.exit(0 if crosscheck(qs, args.maxn, args.brute_max) else 1)
    if args.cmd == 'point':
        if args.a < 1 or args.b < 1: ap.error('a, b >= 1')
        if args.brute and args.a + args.b > 10: ap.error('--brute needs a + b <= 10')
        R = kab(args.a, args.b, q, args.tie, exact=True)
        print(f'K_{args.a},{args.b} q={q} tie={args.tie}: s* = {R["s"]} = {float(R["s"]):.12f} at mu = {R["mu"]}')
        print(f'  gamma_P = {float(R["gP"]):.12f}, gamma_Q = {float(R["gQ"]):.12f}; lines (f-ratio, conf-ratio): '
              f'P {tuple(float(x) for x in R["lines"][0])}, Q {tuple(float(x) for x in R["lines"][1])}')
        if args.brute:
            gb, Pb = brute(args.a, args.b, q, args.tie)
            eq = all(gb[v] == (R['gP'] if v < args.a else R['gQ']) for v in range(args.a + args.b)) and \
                all(Pb[v] == (R['cP'] if v < args.a else R['cQ']) for v in range(args.a + args.b))
            print(f'  brute force over pairs (Fractions): {"EQUAL" if eq else "DIFF"}')
            sys.exit(0 if eq else 1)
        return
    if args.cmd == 'table':
        if args.amax < 1 or args.step < 1: ap.error('amax, step >= 1')
        lo = args.amin or args.step
        sizes = sorted(set([1] + list(range(lo, args.amax + 1, args.step))))
        qq = q if args.exact else float(q)
        worst = None
        print(f'q={q} sizes (a and b): {sizes}')
        for tie in 'ab':
            for a in sizes:
                row = []
                for b in sizes:
                    R = kab(a, b, qq, tie, exact=args.exact)
                    row.append(f'{float(R["s"]):.4f}')
                    if worst is None or R['s'] < worst[0]: worst = (R['s'], a, b, tie, R['mu'])
                print(f'q={q} tie={tie} a={a}: ' + ' '.join(row), flush=True)
        print(f'q={q} {"exact" if args.exact else "float"} grid {{1}} + {lo}..{args.amax} step {args.step}: min s* = '
              f'{float(worst[0]):.6f} at a={worst[1]} b={worst[2]} tie={worst[3]} mu={float(worst[4]):.4f}')
        return
    if args.cmd == 'poisson':
        A = args
        if A.la_step <= 0 or A.lb_step <= 0 or A.la_min < 0 or A.lb_min < 0: ap.error('steps > 0, minima >= 0')
        def grid(lo, hi, st):
            out, k = [], 0
            while lo + k * st <= hi + 1e-9: out.append(round(lo + k * st, 9)); k += 1
            return out
        GA, GB = grid(A.la_min, A.la_max, A.la_step), grid(A.lb_min, A.lb_max, A.lb_step)
        if not A.quiet: print(f'poisson la in {GA[0]}..{GA[-1]} ({len(GA)}), lb in {GB[0]}..{GB[-1]} ({len(GB)}) '
                              '[numerical: float, Poisson tails beyond max(l)+14sqrt(max(l))+40 dropped]')
        worst = None
        for tie in 'ab':
            for la in GA:
                row = []
                for lb in GB:
                    s, mu, *_ = poisson_s(la, lb, tie)
                    row.append(f'{s:.4f}')
                    if worst is None or s < worst[0]: worst = (s, la, lb, tie, mu)
                if not A.quiet: print(f'poisson tie={tie} la={la}: ' + ' '.join(row), flush=True)
        print(f'poisson grid la {GA[0]}..{GA[-1]} step {A.la_step}, lb {GB[0]}..{GB[-1]} step {A.lb_step}: '
              f'min s* = {worst[0]:.6f} at la={worst[1]} lb={worst[2]} tie={worst[3]} mu={worst[4]:.4f}')
        return
    if args.cmd == 'star':
        q = Fraction(args.q)
        if not 0 < q < 1 or args.bmax < 1: ap.error('q in (0,1), bmax >= 1')
        for tie in 'ab':
            vals = [(kab(1, b, float(q), tie, exact=False)['s'], b) for b in range(1, args.bmax + 1)]
            sv, b = min(vals)
            R = kab(1, b, q, tie, exact=True)
            print(f'star K_1,b q={q} tie={tie} (tie {"to the centre" if tie == "a" else "to the leaves"}), b = 1..'
                  f'{args.bmax}: float min s* = {sv:.10f} at b = {b} (bq = {float(b * q):.3f}); exact there: '
                  f's* = {float(R["s"]):.12f} at mu = {float(R["mu"]):.6f}, |float - exact| = {abs(sv - float(R["s"])):.1e}')
        return
    if args.cmd == 'starlimit':
        # closed form for la = 0, ties to the centre (conf_bipartite.md §3): beta = 1 - l^2/(2(1+l)^2),
        # alpha = e^l/(2(1+l)); s0 = beta if alpha <= beta else 1 - (1-beta)/(2(alpha-beta+1/2)).
        def s0(l):
            be = 1 - l * l / (2 * (1 + l) ** 2); al = math.exp(l) / (2 * (1 + l))
            return be if al <= be else 1 - (1 - be) / (2 * (al - be + 0.5))
        md = 0.0
        for k in range(1, 401):
            l = k / 100
            md = max(md, abs(s0(l) - poisson_s(0.0, l, 'a')[0]))
        print(f'starlimit: closed form s0(l) vs poisson_s(0, l, tie a) on l = 0.01..4.00: max |diff| = {md:.1e}')
        g = lambda l: math.exp(l) * (1 + l) - (l * l + 4 * l + 2)     # alpha = beta  <=>  g = 0
        lo, hi = 1.0, 2.0
        assert g(lo) < 0 < g(hi)
        for _ in range(100):
            mid = (lo + hi) / 2
            if g(mid) < 0: lo = mid
            else: hi = mid
        ls = (lo + hi) / 2
        scan = min((s0(k / 10000), k / 10000) for k in range(1, 100001))
        print(f'starlimit: alpha = beta at l* = {ls:.10f} (root of e^l(1+l) = l^2+4l+2), s0(l*) = {s0(ls):.10f}; '
              f'scan of s0 on l = 0.0001..10 step 1e-4: min {scan[0]:.10f} at l = {scan[1]}')
        return


if __name__ == '__main__':
    main()
