"""Exact check of the split-averaged two-copy count on odd cycles C_n, n = 2k+1 (Erdős #530, (C_max)).

For a rule f (f(Y) = the maximum-a independent subset of Y), h(Y) = {v : v in f(Y + v)}.
A pattern e in {0,1,2}^V has D = e^-1(2), O = e^-1(1), R = D u O; a split S of O gives A = D u S,
B = D u (O - S) and K(S) = h(A) n h(B) n R.  mu(e) = 2^-|O| sum_S |K(S)|  (an exact Fraction).
The claim (OC_k) is mu(e) <= k.  See NOTES.md in this folder for the statements checked here.

Checks (every comparison is exact: integer weights, integer split sums):
  mu      mu(e) <= k on every pattern (--patterns all) or every pattern with R = V (--patterns rv;
          patterns with a zero are Corollary Z, proved from Lemma E, which is checked separately).
  E       Lemma E: for every edge uv, #splits with u,v in K <= #splits with u,v not in K.
  I       Lemma I: if O has no edge, K(S) is independent at every split.
  D       Lemma D: for a dominant y (a_y > a_x + a_z), y in f(Y) whenever y in Y, y in h(Y) always,
          and x, z not in h(Y) whenever y in Y.
  F2      Lemma F2 (fold at a non-dominant strict local max y): h(Y) for Y containing y, from h' on C_{n-2}.
  F       Proposition F: for e_y = 2, at every split K - {x,y,z} = K' - {w} and |K| <= 1 + |K'|.
Lemma E and Prop. F visit every split of every pattern, so they are run on every --lemma-every-th rule.
Sources of rules:  --rules FILE.json (f[Y] lists as written by ../cmax/enum_rules.py; no weights, so
only mu, E, I are checked)  or  --random N --seed S (integer weights, three distributions).
A weight vector is generic when every comparison in the arc DP is strict; then every Y has a unique
maximum-weight independent subset.  Non-generic draws are redrawn and counted.
Exit code 0 iff no check fails, and, with --expect-fail M, iff exactly M rules have some mu(e) > k."""
import sys, json, random, argparse, math, time
from fractions import Fraction as Fr
from concurrent.futures import ProcessPoolExecutor

if not __debug__:
    raise RuntimeError("run without -O: the checks use assert")


class NonGeneric(Exception):
    pass


def rot(m, n, full):
    """bit v of the result is bit v+1 of m (cyclically)."""
    return ((m >> 1) | (m << (n - 1))) & full


def rule_from_weights(n, a):
    """f[Y] for all Y, exact integer arithmetic; raises NonGeneric on any DP tie."""
    full = (1 << n) - 1
    T = {}
    for s in range(n):
        T[(s, 0)] = 0  # empty arc (needed for n = 3, where c2 = {0} + the arc of length n - 3 = 0)
        ws = [(0, 0)]
        for L in range(1, n):
            v = (s + L - 1) % n
            w1, s1 = ws[-1]
            w2, s2 = ws[-2] if L >= 2 else (0, 0)
            if w2 + a[v] == w1:
                raise NonGeneric
            ws.append((w2 + a[v], s2 | 1 << v) if w2 + a[v] > w1 else (w1, s1))
            T[(s, L)] = ws[-1][1]
    wt = lambda S: sum(a[v] for v in range(n) if S >> v & 1)
    c1 = T[(1, n - 1)]
    c2 = 1 | T[(2, n - 3)]
    if wt(c1) == wt(c2):
        raise NonGeneric
    f = [0] * (1 << n)
    f[full] = c1 if wt(c1) > wt(c2) else c2
    for Y in range(full):
        z = next(v for v in range(n) if not Y >> v & 1)
        S = 0
        v = (z + 1) % n
        cnt = 0
        while cnt < n - 1:
            if Y >> v & 1:
                st = v
                L = 0
                while Y >> v & 1 and cnt < n - 1:
                    L += 1
                    v = (v + 1) % n
                    cnt += 1
                S |= T[(st, L)]
            else:
                v = (v + 1) % n
                cnt += 1
        f[Y] = S
    return f


def h_of(n, f):
    h = [0] * (1 << n)
    for Y in range(1 << n):
        m = 0
        for v in range(n):
            if f[Y | 1 << v] >> v & 1:
                m |= 1 << v
        h[Y] = m
    return h


def check_rule_basic(n, f):
    """f[Y] is an independent subset of Y (sanity for JSON rules)."""
    full = (1 << n) - 1
    for Y in range(1 << n):
        assert f[Y] & ~Y == 0 and f[Y] & rot(f[Y], n, full) == 0, ("bad rule", Y)


def mu_scan(n, h, patterns, lemmaE, omega=None):
    """Returns ((max mu, its (D,O)), #patterns, patterns with mu > k, failures, (max mu on case Omega, #Omega)).
    Checks Lemma I on every pattern and Lemma E when lemmaE is set.  omega = (lmax mask) for a rule
    with no dominant vertex, else None (then no pattern is counted as Omega)."""
    full = (1 << n) - 1
    k = (n - 1) // 2
    best = (Fr(-1), None)
    om_best = Fr(-1)
    n_om = 0
    npat = 0
    fails = []
    over = []
    for D in range(1 << n):
        rest = full & ~D
        Os = [rest] if patterns == 'rv' else None
        if Os is None:
            Os = []
            O = rest
            while True:
                Os.append(O)
                if O == 0:
                    break
                O = (O - 1) & rest
        for O in Os:
            R = D | O
            npat += 1
            Oindep = (O & rot(O, n, full)) == 0
            tot = 0
            nsplit = 0
            if lemmaE:
                inn = [0] * n
                out = [0] * n
            S = O
            while True:
                A = D | S
                B = D | (O & ~S)
                K = h[A] & h[B] & R
                tot += K.bit_count()
                nsplit += 1
                if Oindep and K & rot(K, n, full):
                    fails.append(('I', D, O, S))
                if lemmaE:
                    bi = K & rot(K, n, full)          # bit v: v, v+1 both in K
                    bo = ~(K | rot(K, n, full)) & full  # bit v: v, v+1 both out of K
                    while bi:
                        v = (bi & -bi).bit_length() - 1
                        inn[v] += 1
                        bi &= bi - 1
                    while bo:
                        v = (bo & -bo).bit_length() - 1
                        out[v] += 1
                        bo &= bo - 1
                if S == 0:
                    break
                S = (S - 1) & O
            assert nsplit == 1 << O.bit_count()
            mu = Fr(tot, nsplit)
            if mu > best[0]:
                best = (mu, (D, O))
            if mu > k:
                over.append((D, O, mu))
            if omega is not None and R == full and not D & omega and not Oindep:
                n_om += 1
                om_best = max(om_best, mu)
            if lemmaE and any(inn[v] > out[v] for v in range(n)):
                fails.append(('E', D, O))
    return best, npat, over, fails, (om_best, n_om)


def fold_checks(n, a, f, h, lemma_split, rng_pat):
    """Lemma D, Lemma F2 and (if lemma_split) Prop. F, for every relevant y. Returns failure list."""
    full = (1 << n) - 1
    fails = []
    for y in range(n):
        x, z = (y - 1) % n, (y + 1) % n
        bx, by, bz = 1 << x, 1 << y, 1 << z
        if a[y] > a[x] + a[z]:  # dominant: Lemma D
            for Y in range(1 << n):
                if not h[Y] & by:
                    fails.append(('D-h', y, Y))
                if Y & by and (not f[Y] & by or h[Y] & (bx | bz)):
                    fails.append(('D', y, Y))
            continue
        if not (a[y] > a[x] and a[y] > a[z]):
            continue
        # fold: G' = C_{n-2}, index 0 = w, index i = path[i-1], path = z+1, ..., x-1
        path = [(z + 1 + i) % n for i in range(n - 3)]
        ap = [a[x] + a[z] - a[y]] + [a[v] for v in path]
        assert 0 < ap[0] < min(a[x], a[z])
        fp = rule_from_weights(n - 2, ap)  # genericity of a' (Lemma F1): a NonGeneric here is a failure
        hp = h_of(n - 2, fp)

        def mp(Y):
            m = 0
            for i, v in enumerate(path):
                if Y >> v & 1:
                    m |= 1 << (i + 1)
            if Y & bx and Y & bz:
                m |= 1
            return m

        back = {}

        def bk(m):
            r = back.get(m)
            if r is None:
                r = sum(1 << path[i - 1] for i in range(1, n - 2) if m >> i & 1)
                back[m] = r
            return r

        xyz = bx | by | bz
        # Lemma F2 on every Y containing y
        for Y in range(1 << n):
            if not Y & by:
                continue
            W = bool(hp[mp(Y & ~xyz)] & 1)
            hy = h[Y]
            ok = (hy & ~xyz) == bk(hp[mp(Y)] & ~1)
            ok &= bool(hy & bx) == (bool(Y & bz) and W)
            ok &= bool(hy & bz) == (bool(Y & bx) and W)
            ok &= bool(hy & by) == (not (Y & bx and Y & bz and W))
            if not ok:
                fails.append(('F2', y, Y))
        if not lemma_split:
            continue
        # Prop. F: every pattern with e_y = 2 (all patterns for n <= 9, else a random 1/16 of them)
        for D in range(1 << n):
            if not D & by:
                continue
            rest = full & ~D
            O = rest
            while True:
                if n <= 9 or lemma_split == 2 or rng_pat.random() < 1 / 16:
                    R = D | O
                    S = O
                    while True:
                        A = D | S
                        B = D | (O & ~S)
                        K = h[A] & h[B] & R
                        Ap, Bp = mp(A), mp(B)
                        Kp = hp[Ap] & hp[Bp] & (Ap | Bp)
                        if (K & ~xyz) != bk(Kp & ~1) or K.bit_count() > 1 + Kp.bit_count():
                            fails.append(('F', y, D, O, S))
                        if S == 0:
                            break
                        S = (S - 1) & O
                if O == 0:
                    break
                O = (O - 1) & rest
    return fails


def classify(n, a, D, O):
    """case of an R = V pattern in NOTES.md §5."""
    full = (1 << n) - 1
    if (D | O) != full:
        return 'zero'
    if any(a[y] > a[y - 1] + a[(y + 1) % n] for y in range(n)):
        return 'dominant'
    lmax = [y for y in range(n) if a[y] > a[y - 1] and a[y] > a[(y + 1) % n]]
    if any(D >> y & 1 for y in lmax):
        return 'fold'
    if O & rot(O, n, full) == 0:
        return 'O-indep'
    return 'Omega'


def draw_weights(n, rng, kind):
    if kind == 0:
        return [rng.randint(1, 10 ** 6) for _ in range(n)]
    if kind == 1:
        return [max(1, int(10 ** 6 * math.exp(rng.gauss(0, 1.5)))) for _ in range(n)]
    return [rng.randint(10 ** 6, 2 * 10 ** 6) for _ in range(n)]  # balanced: no dominant vertex


def draw_rule(n, idx, seed):
    """the idx-th generic weight vector of the run with this seed: (rng, a, f, #redraws)."""
    rng = random.Random(seed * 1000003 + idx)
    redraws = 0
    while True:
        a = draw_weights(n, rng, idx % 3)
        try:
            return rng, a, rule_from_weights(n, a), redraws
        except NonGeneric:
            redraws += 1


def digest_line(r):
    """per-rule line hashed by --digest; split_full.c prints the same digest."""
    mu, om = r['mu'], r['om']
    return f"{r['idx']} {mu.numerator}/{mu.denominator} {r['npat']} {om[1]} {om[0].numerator}/{om[0].denominator}\n"


def fnv1a64(h, s):
    for b in s.encode():
        h = ((h ^ b) * 1099511628211) % (1 << 64)
    return h


def job(args):
    n, idx, seed, patterns, lemma = args
    rng, a, f, redraws = draw_rule(n, idx, seed)
    h = h_of(n, f)
    dominant = any(a[y] > a[y - 1] + a[(y + 1) % n] for y in range(n))
    lmax = sum(1 << y for y in range(n) if a[y] > a[y - 1] and a[y] > a[(y + 1) % n])
    best, npat, over, fails, om = mu_scan(n, h, patterns, lemma, None if dominant else lmax)
    try:
        fails += fold_checks(n, a, f, h, lemma, rng)
    except NonGeneric:
        fails.append(('F1-generic', a))
    cases = {}
    if best[1] is not None:
        cases_best = classify(n, a, *best[1])
    else:
        cases_best = None
    return dict(idx=idx, a=a, redraws=redraws, mu=best[0], at=best[1], case=cases_best, om=om,
                npat=npat, over=over, fails=fails[:5], nfail=len(fails))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('n', type=int)
    p.add_argument('--rules', help='JSON list of rules f (as from ../cmax/enum_rules.py)')
    p.add_argument('--weights', help='with --rules: JSON list of integer weight vectors, one per rule (class_weights.py);'
                   ' each must rebuild its stored rule exactly, and then D, F2, Prop. F and case (Omega) run too')
    p.add_argument('--random', type=int, default=0, help='number of random generic weight vectors')
    p.add_argument('--seed', type=int, default=530)
    p.add_argument('--patterns', choices=['all', 'rv'], default='all')
    p.add_argument('--lemma-every', type=int, default=1, help='run Lemma E and Prop. F on every m-th rule')
    p.add_argument('--fold-all', action='store_true',
                   help='Prop. F at every pattern with e_y = 2 also for n >= 11 (default there: a random 1/16);'
                        ' with --lemma-every 1 this is the full-coverage run in pure Python')
    p.add_argument('--jobs', type=int, default=4)
    p.add_argument('--expect-fail', type=int, default=0, help='number of rules expected to have mu > k')
    p.add_argument('--dump-weights', action='store_true',
                   help='only print the --random weight vectors as "idx a_0 ... a_n-1" lines (input of split_full.c)')
    p.add_argument('--digest', action='store_true',
                   help='print the FNV-1a 64 digest of the per-rule lines (compare with split_full.c; needs --patterns all)')
    args = p.parse_args()
    n = args.n
    assert n % 2 == 1 and n >= 5
    k = (n - 1) // 2
    if args.dump_weights:
        for i in range(args.random):
            print(i, *draw_rule(n, i, args.seed)[1])
        return
    t0 = time.time()
    print(f'split_check n={n} k={k} patterns={args.patterns} lemma_every={args.lemma_every}', flush=True)
    bad = 0
    nover = 0
    worst = Fr(-1)
    if args.rules:
        rules = json.load(open(args.rules))
        print(f'{len(rules)} rules from {args.rules}', flush=True)
        weights = json.load(open(args.weights)) if args.weights else None
        if weights is not None:
            assert len(weights) == len(rules)
            print(f'weights from {args.weights}: each vector must rebuild its rule exactly', flush=True)
        om_max, om_pat, om_rules = Fr(-1), 0, 0
        for i, f in enumerate(rules):
            assert len(f) == 1 << n
            check_rule_basic(n, f)
            h = h_of(n, f)
            lemma = (2 if args.fold_all else 1) if i % args.lemma_every == 0 else 0
            if weights is None:
                best, npat, over, fails, _ = mu_scan(n, h, args.patterns, lemma)
            else:
                a = weights[i]
                assert len(a) == n and all(isinstance(x, int) and x > 0 for x in a)
                assert rule_from_weights(n, a) == f, ('weights do not realize rule', i)
                dominant = any(a[y] > a[y - 1] + a[(y + 1) % n] for y in range(n))
                lmax = sum(1 << y for y in range(n) if a[y] > a[y - 1] and a[y] > a[(y + 1) % n])
                best, npat, over, fails, om = mu_scan(n, h, args.patterns, lemma, None if dominant else lmax)
                try:
                    fails += fold_checks(n, a, f, h, lemma, random.Random(args.seed * 1000003 + i))
                except NonGeneric:
                    fails.append(('F1-generic', a))
                if om[1]:
                    om_rules += 1
                    om_pat += om[1]
                    om_max = max(om_max, om[0])
            worst = max(worst, best[0])
            if over:
                nover += 1
                D, O, mu = max(over, key=lambda t: t[2])
                print(f'rule {i}: mu > k at {len(over)} patterns, max {mu} at D={D:0{n}b} O={O:0{n}b}', flush=True)
                for D, O, mu in sorted(over):
                    print(f'  mu = {mu} at D={D:0{n}b} O={O:0{n}b} (bit v from the right is vertex v)', flush=True)
            if fails:
                bad += 1
                print(f'rule {i}: LEMMA FAILURE {fails[:5]}', flush=True)
        print(f'max mu over all rules and patterns: {worst}', flush=True)
        if weights is not None:
            print(f'all {len(rules)} weight vectors rebuild their rules; Lemma D and F2 ran on every rule, Lemma E and'
                  f' Prop. F on every rule with index divisible by {args.lemma_every}; case Omega: {om_pat} patterns in {om_rules} rules,'
                  f' max mu there {om_max}', flush=True)
    if args.random:
        cnt = {}
        redraws = 0
        om_max, om_pat, om_rules, om_tight = Fr(-1), 0, 0, 0
        jobs = [(n, i, args.seed, args.patterns, (2 if args.fold_all else 1) if i % args.lemma_every == 0 else 0)
                for i in range(args.random)]
        dg = 1469598103934665603
        with ProcessPoolExecutor(args.jobs) as ex:
            for r in ex.map(job, jobs, chunksize=8):
                if not r['nfail']:
                    dg = fnv1a64(dg, digest_line(r))
                redraws += r['redraws']
                if r['om'][1]:
                    om_rules += 1
                    om_pat += r['om'][1]
                    om_max = max(om_max, r['om'][0])
                    om_tight += r['om'][0] == k
                worst = max(worst, r['mu'])
                if r['mu'] == k:
                    cnt[r['case']] = cnt.get(r['case'], 0) + 1
                if r['over']:
                    nover += 1
                    D, O, mu = max(r['over'], key=lambda t: t[2])
                    print(f"COUNTEREXAMPLE a={r['a']} D={D:0{n}b} O={O:0{n}b} mu={mu} > {k}", flush=True)
                if r['nfail']:
                    bad += 1
                    print(f"rule {r['idx']} a={r['a']}: LEMMA FAILURE {r['fails']}", flush=True)
                if (r['idx'] + 1) % 1000 == 0:
                    print(f"  {r['idx'] + 1} rules, max mu {worst}, {time.time() - t0:.0f} s", flush=True)
        print(f'{args.random} random rules ({redraws} non-generic draws redrawn); max mu {worst};'
              f' rules whose max mu = k, by the case of the first maximising pattern: {sorted(cnt.items())}', flush=True)
        print(f'case Omega (open in NOTES.md): {om_pat} patterns in {om_rules} rules, max mu there {om_max},'
              f' {om_tight} rules attain mu = k there', flush=True)
        if args.digest:
            print(f'digest fnv1a64 {dg:016x} over {args.random - bad} rules (patterns={args.patterns})', flush=True)
    ok = bad == 0 and nover == args.expect_fail
    print(f'rules with mu > k: {nover} (expected {args.expect_fail}); rules with a lemma failure: {bad};'
          f' {time.time() - t0:.0f} s; {"OK" if ok else "FAIL"}', flush=True)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
