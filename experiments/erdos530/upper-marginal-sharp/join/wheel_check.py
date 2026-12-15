#!/usr/bin/env python3
"""Exact checks for wheels.md: (C_max) and the wheel facet x(rim) + k x_h <= k on W_{2k+1} = C_{2k+1} v K1.

Standard library only.  Every decision is in integers or Fractions.  Refuses to run under python -O.

Vertices: rim 0..n-1 (cycle i ~ i+1 mod n), hub n.  A rule is the generic maximum rule with integer rim weights a
and hub weight t: inside X it takes the maximum-cardinality stable set of largest weight.  (a, t) is generic
(wheels.md Sec. 2) iff every rim subset Y has a unique heaviest maximum-cardinality stable set and t != a_v for every
v; wheel_rule returns None otherwise.  So with hub present the rule takes {h} iff the rim part Y has alpha(Y) <= 1
and t > M(Y) (M = largest weight of a vertex of Y, 0 if Y is empty), and otherwise the rim rule's set f(Y)
(wheels.md Sec. 2).

Subcommands
  local             Lemma L (wheels.md Sec. 3) exhaustively: every path forest R on <= 4 vertices, every maximum
                    rule on R (all tie-breaks), every down-closed hub family of cliques, every pattern.  Prints the
                    least k with mu_W <= k over the patterns where the hub enters K at some split (expected 2).
  rules             --n 5 7 9 11 --rules 2000 2000 500 500: random generic (a, t).  For each rule and each of
                    four rational pi (homogeneous, heterogeneous, pi_h = 1, and the hub-only corner (0,..,0,1)):
                    exact gamma by enumerating X, the wheel facet and the triangle facets.  On sampled patterns
                    it checks, split by split, Lemma Dom (K_W cap rim within K_rim), Lemma H (a split with the hub in K
                    forces |R cap rim| <= 4 inside two rim cliques of weight < t), mu_W <= k at patterns with a hub
                    split (Lemma L), mu_W <= mu_rim at the others, and Corollary Z (mu_rim <= k) at every pattern
                    whose rim part has a zero.  Every --bern-every-th rule (n <= 9) also checks the Bernstein identity
                    k - LHS(pi) = sum_e B_e(pi) (k - mu_W(e)) over all 3^(n+1) patterns.
                    --negative-control lowers the right-hand side to k - 1/10: the corner must violate it (rc 1).
"""
import argparse, itertools, random, sys, time
from fractions import Fraction as Fr

if not __debug__:
    sys.exit('wheel_check.py relies on assert; run it without -O')


# ---------------------------------------------------------------- the generic maximum rule on the wheel
def rim_table(n, a):
    """For every rim mask Y: (card, weight, set) of the unique maximum-cardinality stable set of C_n[Y] of largest
    weight, or None if a has a tie there.  Lowest-vertex recursion: v out, or v in and its neighbours out."""
    nb = [(1 << ((i + 1) % n)) | (1 << ((i - 1) % n)) for i in range(n)]
    tab = [None] * (1 << n)
    tie = [False] * (1 << n)
    tab[0] = (0, 0, 0)
    for Y in range(1, 1 << n):
        v = (Y & -Y).bit_length() - 1
        c1, w1, s1 = tab[Y & ~(1 << v)]
        c2, w2, s2 = tab[Y & ~(1 << v) & ~nb[v]]
        o1, o2 = (c1, w1), (c2 + 1, w2 + a[v])
        if o1 > o2: tab[Y] = (c1, w1, s1); tie[Y] = tie[Y & ~(1 << v)]
        elif o2 > o1: tab[Y] = (c2 + 1, w2 + a[v], s2 | 1 << v); tie[Y] = tie[Y & ~(1 << v) & ~nb[v]]
        else: tab[Y] = (c1, w1, s1); tie[Y] = True
    return tab, tie


def wheel_rule(n, a, t):
    """F[Z] for every Z over n+1 bits (hub = bit n), or None if (a, t) is not generic."""
    tab, tie = rim_table(n, a)
    if any(tie): return None
    full = (1 << n) - 1; hb = 1 << n
    if t in a: return None                                       # t = M(Y) for a one-vertex Y
    hubwin = [tab[Y][0] <= 1 and t > tab[Y][1] for Y in range(1 << n)]
    F = [0] * (1 << (n + 1))
    for Z in range(1 << (n + 1)):
        Y = Z & full
        F[Z] = hb if (Z & hb and hubwin[Y]) else tab[Y][2]
    return dict(n=n, a=a, t=t, F=F, f=[tab[Y][2] for Y in range(1 << n)], hubwin=hubwin, k=(n - 1) // 2)


def draw_rule(n, rng):
    while True:
        mode = rng.randrange(3)
        if mode == 0: a = [rng.randint(1, 10 ** 6) for _ in range(n)]
        elif mode == 1: a = [int(10 ** (6 * rng.random())) + rng.randint(0, 9) for _ in range(n)]
        else: a = [rng.randint(1, 30) * 1000 + rng.randint(0, 999) for _ in range(n)]
        s = sorted(a); tm = rng.randrange(4)
        if tm == 0: t = rng.randint(1, s[0])                     # below every rim weight
        elif tm == 1: t = s[-1] + rng.randint(1, 10 ** 6)         # above every rim weight
        else: t = rng.randint(s[0], s[-1])                        # in between
        R = wheel_rule(n, a, t)
        if R is not None: return R


# ---------------------------------------------------------------- exact gamma and the facets
def gammas(R, pis, D):
    """gamma_v as Fractions, pi_v = pis[v]/D, by enumerating X (wheels.md Sec. 5)."""
    n = R['n']; N = n + 1; F = R['F']
    P = [1] * (1 << N)
    for Z in range(1 << N):
        p = 1
        for v in range(N): p *= pis[v] if Z >> v & 1 else D - pis[v]
        P[Z] = p
    out = []
    for v in range(N):
        b = 1 << v; s = 0
        for Z in range(1 << N):
            if Z & b: continue
            if F[Z | b] & b: s += P[Z] + P[Z | b]                # P(X - v = Z) = (P(Z) + P(Z + v)) / D^N
        out.append(Fr(s, D ** N))
    return out


def facet_values(R, pis, D):
    n = R['n']; k = R['k']; g = gammas(R, pis, D)
    pi = [Fr(p, D) for p in pis]; y = [pi[v] * (2 - pi[v]) * g[v] ** 2 for v in range(n + 1)]
    wheel = sum(y[:n]) + k * y[n]
    tri = max(y[i] + y[(i + 1) % n] + y[n] for i in range(n))
    return wheel, tri, g


# ---------------------------------------------------------------- patterns and splits
def h_of(F, Z, v):
    return F[Z | 1 << v] >> v & 1


def pattern_stats(R, e):
    """e in {0,1,2}^(n+1) (2 = both copies, 1 = one copy).  Returns mu_W, mu_rim, hub-split count, and checks Dom."""
    n = R['n']; N = n + 1; F = R['F']; f = R['f']; k = R['k']; full = (1 << n) - 1
    Dm = sum(1 << v for v in range(N) if e[v] == 2); O = [v for v in range(N) if e[v] == 1]
    Rm = Dm | sum(1 << v for v in O)
    sW = 0; sR = 0; nh = 0; NS = 1 << len(O)
    for sb in range(NS):
        S = sum(1 << O[i] for i in range(len(O)) if sb >> i & 1)
        A = Dm | S; B = Dm | (Rm & ~S & ((1 << N) - 1))
        KW = 0; KR = 0
        for v in range(N):
            if not Rm >> v & 1: continue
            bv = 1 << v
            if F[(A & ~bv) | bv] >> v & 1 and F[(B & ~bv) | bv] >> v & 1: KW |= bv
            if v < n and f[(A & full & ~bv) | bv] >> v & 1 and f[(B & full & ~bv) | bv] >> v & 1: KR |= bv
        assert KW & full & ~KR == 0, ('Lemma Dom', R['a'], R['t'], e, S)
        hin = KW >> n & 1
        if hin:                                                   # Lemma H
            nh += 1
            Ar, Br = A & full, B & full
            for Y in (Ar, Br):
                assert R['hubwin'][Y], ('Lemma H: hub in K without winning', e, S)
                assert bin(Y).count('1') <= 2 and (bin(Y).count('1') < 2 or any(Y == (1 << i) | (1 << ((i + 1) % n)) for i in range(n)))
            Rr = Rm & full
            assert bin(Rr).count('1') <= 4 and all(R['a'][v] < R['t'] for v in range(n) if Rr >> v & 1), ('Lemma H', e)
        sW += bin(KW & full).count('1') + k * hin
        sR += bin(KR).count('1')
    return Fr(sW, NS), Fr(sR, NS), nh, NS


def random_pattern(n, rng):
    N = n + 1; c = rng.randrange(4)
    if c == 0:                                                    # full rim support
        e = [rng.choice((1, 2)) for _ in range(n)] + [rng.randrange(3)]
    elif c == 1:                                                  # small rim support inside two rim cliques
        i = rng.randrange(n); j = rng.randrange(n)
        sup = {i, j} | ({(i + 1) % n} if rng.random() < 0.5 else set()) | ({(j + 1) % n} if rng.random() < 0.5 else set())
        e = [rng.choice((1, 2)) if v in sup else 0 for v in range(n)] + [rng.choice((1, 2))]
    else:
        e = [rng.randrange(3) for _ in range(N)]
    return e


def bern_identity(R, pis, D, wheel_lhs, rhs):
    """sum_e B_e(pi) (rhs - mu_W(e)) == rhs - LHS(pi) over all 3^(n+1) patterns (cmax/NOTES.md Sec. 2 Remark)."""
    n = R['n']; N = n + 1; pi = [Fr(p, D) for p in pis]
    basis = [[(1 - x) ** 2, 2 * x * (1 - x), x * x] for x in pi]
    tot = Fr(0); minc = None
    for e in itertools.product(range(3), repeat=N):
        mu, _, _, _ = pattern_stats(R, e)
        c = rhs - mu; minc = c if minc is None or c < minc else minc
        w = Fr(1)
        for v in range(N): w *= basis[v][e[v]]
        tot += w * c
    assert tot == rhs - wheel_lhs, ('Bernstein identity', R['a'], R['t'])
    return minc


def cmd_rules(args):
    rng = random.Random(args.seed); bad = 0; neg_hits = 0
    for n, cnt in zip(args.n, args.rules):
        k = (n - 1) // 2; rhs = Fr(k) - (Fr(1, 10) if args.negative_control else 0)
        t0 = time.time(); worst = Fr(-10 ** 9); worst_tri = Fr(0); worst_at = None
        pats = 0; hpats = 0; dom_full = 0; zpats = 0; fullfail_rim = 0; fullfail_W = 0; bern = 0; bern_min = None
        bad_n = 0; corner_n = 0                                   # violations on this wheel (negative control)
        for r in range(cnt):
            R = draw_rule(n, rng)
            D = 100
            q = rng.randint(1, 99)
            pis_list = [[q] * (n + 1),
                        [rng.randint(1, 99) for _ in range(n + 1)],
                        [rng.randint(1, 99) for _ in range(n)] + [D],
                        [0] * n + [D]]                            # hub-only corner: wheel value exactly k
            if r % 10 == 0: pis_list.append([99] * (n + 1))
            for pis in pis_list:
                wv, tv, g = facet_values(R, pis, D)
                assert tv <= 1, ('triangle', R['a'], R['t'], pis)
                if pis == [0] * n + [D]: assert wv == k, ('corner', wv)
                if wv > rhs:
                    bad += 1; bad_n += 1
                    if args.negative_control and pis == [0] * n + [D]: neg_hits += 1; corner_n += 1
                    if bad <= 3: print(f'  VIOLATION n={n} a={R["a"]} t={R["t"]} pi={pis}/{D}: {wv} > {rhs}')
                if pis != [0] * n + [D]:                          # the corner attains k exactly; report the rest
                    if wv - k > worst: worst = wv - k; worst_at = (R['a'], R['t'], pis)
                    worst_tri = max(worst_tri, tv)
            for _ in range(args.patterns):
                e = random_pattern(n, rng); pats += 1
                muW, muR, nh, NS = pattern_stats(R, e)
                full_rim = all(e[v] for v in range(n))
                if nh: hpats += 1; assert muW <= k, ('Lemma L instance', e, muW)
                else: assert muW <= muR, ('Lemma Dom average', e)
                if full_rim:
                    dom_full += 1
                    if muR > k: fullfail_rim += 1
                    if muW > k: fullfail_W += 1
                else:                                             # Corollary Z: every rim pattern with a zero
                    assert muR <= k, ('Corollary Z', e, muR); zpats += 1
            if n <= 9 and args.bern_every and r % args.bern_every == 0 and (n <= 7 or r < args.bern_every * 2):
                pis = pis_list[1]; wv, _, _ = facet_values(R, pis, D)
                m = bern_identity(R, pis, D, wv, Fr(k)); bern += 1
                bern_min = m if bern_min is None or m < bern_min else bern_min
        print(f'W_{n} (k={k}): {cnt} generic maximum rules x {len(pis_list) if cnt else 0}+ rational pi; '
              f'away from the corner, largest wheel LHS - k = {float(worst):.3e}, largest triangle value {float(worst_tri):.9f}; '
              f'the hub-only corner gives exactly k for every rule')
        print(f'  patterns: {pats} sampled, {hpats} with the hub in K at some split (Lemmas H, L hold), '
              f'{dom_full} with full rim support (Dom: mu_W <= mu_rim); full-support patterns with mu_rim > k: '
              f'{fullfail_rim}, with mu_W > k: {fullfail_W}')
        print(f'  Corollary Z (mu_rim <= k) asserted on all {zpats} sampled patterns whose rim part has a zero, '
              f'with or without a hub split')
        if bern:
            print(f'  Bernstein identity exact on {bern} rules over all 3^{n + 1} patterns; least coefficient '
                  f'k - mu_W = {bern_min}')
        if args.negative_control:
            print(f'  negative control on W_{n}: {bad_n} violations, {corner_n} of them at the hub-only corner '
                  f'(value k > k - 1/10), {bad_n - corner_n} at other pi')
        print(f'  {time.time() - t0:.1f} s', flush=True)
    if args.negative_control:
        print(f'negative control: right-hand side k - 1/10; {bad} violations, {neg_hits} at the hub-only corner')
        return 1 if bad else 0
    print('ALL PASS' if bad == 0 else f'{bad} VIOLATIONS')
    return 0 if bad == 0 else 1


# ---------------------------------------------------------------- Lemma L (local), exhaustive
def path_forests():
    def parts(m, mx):
        if m == 0: yield []; return
        for p in range(min(m, mx), 0, -1):
            for rest in parts(m - p, p): yield [p] + rest
    for r in range(5):
        yield from parts(r, r)


def cmd_local(args):
    worst_h = Fr(0); worst_all = Fr(0); cnt = cnth = 0; t0 = time.time(); arg = None
    for P in path_forests():
        r = sum(P); E = set(); v0 = 0
        for p in P:
            for i in range(p - 1): E.add(frozenset({v0 + i, v0 + i + 1}))
            v0 += p
        V = list(range(r))
        stab = lambda S: all(frozenset(x) not in E for x in itertools.combinations(S, 2))
        subsets = [frozenset(S) for m in range(r + 1) for S in itertools.combinations(V, m)]
        def maxsets(Z):
            for m in range(len(Z), -1, -1):
                c = [frozenset(S) for S in itertools.combinations(sorted(Z), m) if stab(S)]
                if c: return c
        choices = [maxsets(Z) for Z in subsets]
        cliques = [Z for Z in subsets if len(Z) <= 1 or (len(Z) == 2 and not stab(Z))]
        ne = [Z for Z in cliques if Z]
        fams = []
        for bits in range(1 << len(ne)):
            Fm = {frozenset()} | {ne[i] for i in range(len(ne)) if bits >> i & 1}
            if all(Z - {x} in Fm for Z in Fm for x in Z): fams.append(Fm)
        nr = 0
        for ch in itertools.product(*choices):
            f = dict(zip(subsets, ch)); nr += 1
            for Hf in fams:
                def Fw(Z, hub): return None if (hub and Z in Hf) else f[Z]
                for lab in itertools.product((1, 2), repeat=r):
                    Dm = frozenset(v for v in V if lab[v] == 2); O = [v for v in V if lab[v] == 1]
                    for eh in (0, 1, 2):
                        hubs = [(False, False)] if eh == 0 else ([(True, True)] if eh == 2 else [(True, False), (False, True)])
                        T = Ns = Hh = 0
                        for sb in range(1 << len(O)):
                            S = frozenset(O[i] for i in range(len(O)) if sb >> i & 1)
                            A = Dm | S; B = Dm | (frozenset(O) - S)
                            for ha, hb in hubs:
                                Ns += 1
                                for v in V:
                                    sa = Fw(A | {v}, ha); sbb = Fw(B | {v}, hb)
                                    T += sa is not None and v in sa and sbb is not None and v in sbb
                                Hh += eh > 0 and Fw(A, True) is None and Fw(B, True) is None
                        cnt += 1
                        if Hh == Ns: assert T == 0, ('hub in K at every split but the rim gains', P, lab, eh)
                        need = Fr(T, Ns - Hh) if Hh < Ns else Fr(0)
                        worst_all = max(worst_all, need)
                        if Hh:
                            cnth += 1
                            if need > worst_h: worst_h = need; arg = (P, lab, eh, T, Ns, Hh)
        print(f'  path forest {P}: {nr} maximum rules, {len(fams)} down-closed hub families', flush=True)
    print(f'{cnt} (rule, hub family, pattern) cases; {cnth} with the hub in K at some split')
    print(f'least k with mu_W <= k on those: {worst_h}  (attained at forest {arg[0]}, rim labels {arg[1]}, hub label '
          f'{arg[2]}: sum |K cap R| = {arg[3]} over {arg[4]} splits, hub in K at {arg[5]})')
    print(f'(over all cases, including those without a hub split, which Lemma Dom and Corollary Z handle: {worst_all})')
    print(f'{time.time() - t0:.1f} s')
    assert worst_h == 2, worst_h
    print('Lemma L: PASS (every k >= 2)')
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    sub.add_parser('local')
    r = sub.add_parser('rules')
    r.add_argument('--n', type=int, nargs='+', default=[5, 7, 9, 11])
    r.add_argument('--rules', type=int, nargs='+', default=[2000, 2000, 500, 500])
    r.add_argument('--patterns', type=int, default=20, help='sampled patterns per rule')
    r.add_argument('--bern-every', type=int, default=100)
    r.add_argument('--seed', type=int, default=1)
    r.add_argument('--negative-control', action='store_true')
    args = ap.parse_args()
    if args.cmd == 'rules':
        assert len(args.n) == len(args.rules) and all(n % 2 == 1 and n >= 5 for n in args.n)
    rc = cmd_local(args) if args.cmd == 'local' else cmd_rules(args)
    print(f'[{args.cmd}] rc={rc} : python3 -B wheel_check.py ' + ' '.join(sys.argv[1:]))
    return rc


if __name__ == '__main__':
    sys.exit(main())
