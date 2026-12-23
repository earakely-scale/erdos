"""HEAVYDENSE3 checker (Erdos #530, P1j): a zero-stray layout in class L with t = p(p-1)/6 = Theta(m^{4/5}) wheels.

Usage: python3 -IB heavydense3.py p [p ...]      (p prime, p = 1 mod 6; stdout deterministic; timings to stderr)

Construction (HEAVYDENSE3.md section 2), for a prime p = 1 mod 6:
  H = the 6th powers in F_p^* (index 6), beta_j = g^j (j = 0..5) coset representatives, g a primitive root;
  wheels = points (x, y) with x in H, y in F_p                     (t = p(p-1)/6);
  columns = pairs (s, j), s in F_p, j in 0..5, index i = 6s + j    (n = 6p);
  wheel (x, y) uses column (s, j) iff y = s x + beta_j            (exactly one s for each j: 6 columns);
  base u(x, y) = discrete log of x + y*theta in F_{p^3}^*          (theta a root of an irreducible cubic).
D' = the CHAIN2/BOUND ruler with n = 6p offsets (Sidon incl. doubles), Q = 4 span(D') + 3, sites Q u + d_i + 1.
The script asserts membership in class L (Q > 4 span, Sidon D', distinct bases, index sets pairwise sharing
<= 1 index), the wheel count, and, by exact enumeration of every additive four-set of X, that the
construction has NO stray four-set (max stray load 0 < T5).  For comparison it runs the same packing with
three other base choices (arithmetic u = 0..t-1, random distinct in [0, Delta_log], greedy Sidon) and
asserts HEAVYDENSE Lemmas 1-2 on each row (Lemma 1 also on the zero-stray row: E2 = P there).
Scaling (HEAVYDENSE3.md section 3): it asserts span(D') <= 41 n^2, M <= 168 n^2 p^3 = 6048 p^5 and
t >= (1 - 1/p) m^{4/5} / (6 * 6048^{2/5}), and prints t / m^{4/5} and t / m^{19/24}.
"""
import itertools, os, random, sys, time
from collections import Counter, defaultdict
if not __debug__: raise RuntimeError("run with assertions enabled")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from heavydense import isprime, ruler, sidon_incl_doubles, mian_chowla   # accepted P1h helpers


def prim_root(p):
    fs = [q for q in range(2, p) if (p - 1) % q == 0 and isprime(q)]
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fs))


def cubic_field(p):
    """F_{p^3} = F_p[T]/(T^3 - a T - b) for the first irreducible such cubic; returns (mul, log table, order)."""
    for a in range(p):
        for b in range(1, p):
            if all((x ** 3 - a * x - b) % p for x in range(p)):   # no root => irreducible (degree 3)
                break
        else:
            continue
        break

    def mul(u, v):   # u, v = (c0, c1, c2) for c0 + c1 T + c2 T^2
        c = [0] * 5
        for i in range(3):
            for j in range(3): c[i + j] += u[i] * v[j]
        # T^3 = a T + b, T^4 = a T^2 + b T
        c0 = c[0] + b * c[3]; c1 = c[1] + a * c[3] + b * c[4]; c2 = c[2] + a * c[4]
        return (c0 % p, c1 % p, c2 % p)

    N = p ** 3 - 1
    fs = [q for q in range(2, N + 1) if N % q == 0 and isprime(q)] if N < 10 ** 7 else None

    def power(u, e):
        r = (1, 0, 0)
        while e:
            if e & 1: r = mul(r, u)
            u = mul(u, u); e >>= 1
        return r
    for cand in itertools.product(range(p), repeat=3):
        if cand == (0, 0, 0): continue
        if all(power(cand, N // q) != (1, 0, 0) for q in fs):
            gam = cand; break
    log = {}
    z = (1, 0, 0)
    for e in range(N):
        assert z not in log
        log[z] = e; z = mul(z, gam)
    assert z == (1, 0, 0) and len(log) == N
    return (a, b), log, N


def layout(p):
    assert isprime(p) and p % 6 == 1
    g = prim_root(p)
    H = sorted({pow(x, 6, p) for x in range(1, p)}); assert len(H) == (p - 1) // 6
    beta = [pow(g, j, p) for j in range(6)]
    assert len({pow(bj, (p - 1) // 6, p) for bj in beta}) == 6       # distinct cosets of H
    W = [(x, y) for x in H for y in range(p)]
    S = []
    for (x, y) in W:
        xi = pow(x, p - 2, p)
        S.append(tuple(6 * ((y - beta[j]) * xi % p) + j for j in range(6)))
    return W, S


def analyse(p, kind, W, S, u, Dp, Q, out):
    n = 6 * p; span = Dp[-1]; t = len(W)
    assert len(set(u)) == t and min(u) >= 0
    Delta = max(u) - min(u)
    site = {}
    for b, Sb in enumerate(S):
        for i in Sb:
            v = Q * u[b] + Dp[i] + 1
            assert v not in site; site[v] = (b, i)
    X = sorted(site); N = len(X); M = X[-1]
    assert N == 6 * t and X[0] >= 1
    col = defaultdict(list)
    for b, Sb in enumerate(S):
        for i in Sb: col[i].append(u[b])
    P = sum(len(c) * (len(c) - 1) for c in col.values())
    r = Counter()
    for c in col.values():
        for a, b in itertools.permutations(c, 2): r[a - b] += 1
    U = len(r); E2 = sum(v * v for v in r.values())
    by_sum = defaultdict(list)
    for a, b in itertools.combinations(X, 2): by_sum[a + b].append((a, b))
    load = Counter(); nq = nsb = 0
    for prs in by_sum.values():
        for (a, b), (c, d) in itertools.combinations(prs, 2):
            nq += 1
            if len({site[v][0] for v in (a, b, c, d)}) == 4:
                nsb += 1
                for v in (a, b, c, d): load[v] += 1
    tot = sum(load.values()); assert tot == 4 * nsb
    avg = tot / N; mx = max(load[v] for v in X)
    lb = P * P / U - 3 * P if U else 0
    assert 8 * nsb >= E2 - 3 * P and E2 * U >= P * P and tot >= lb / 2 and mx >= avg   # HEAVYDENSE L1, L2
    m = M ** 0.5
    print(f"p={p:2d} n={n} t={t} u={kind:5s} Delta={Delta} M={M}: |X|={N} P={P} U={U} E2={E2} quads={nq} "
          f"strays={nsb} avg stray load={avg:.3f} max={mx} | t/m^(4/5)={t / m ** 0.8:.5f} "
          f"t/m^(19/24)={t / m ** (19 / 24):.5f}", flush=True)
    out.append(dict(p=p, kind=kind, nsb=nsb, mx=mx, E2=E2, P=P, M=M, Delta=Delta))
    return nsb, M, Delta, E2, P


def run(p, out):
    n = 6 * p
    W, S = layout(p)
    t = len(W); assert t == p * (p - 1) // 6
    for Sb in S: assert len(set(Sb)) == 6 and len({i % 6 for i in Sb}) == 6
    inc = defaultdict(set)
    for b, Sb in enumerate(S):
        for i in Sb: inc[i].add(b)
    assert all(len(inc[i]) == (p - 1) // 6 for i in range(n))          # every column has |H| wheels
    # (P): two wheels share <= 1 index  <=>  no column pair occurs twice
    seen = set()
    for i in range(n):
        for A, C in itertools.combinations(sorted(inc[i]), 2):
            assert (A, C) not in seen; seen.add((A, C))
    Dp = ruler(n); span = Dp[-1]
    assert sidon_incl_doubles(Dp)
    Q = 4 * span + 3; assert Q > 4 * span
    (ca, cb), log, Nf = cubic_field(p)
    ulog = [log[(x, y, 0)] for (x, y) in W]                          # log of x + y*theta
    nsb, M, Delta, E2, P = analyse(p, 'log', W, S, ulog, Dp, Q, out)
    assert nsb == 0 and E2 == P                                       # zero strays: only trivial coincidences
    assert Delta < p ** 3 - 1 and M <= Q * (p ** 3 - 2) + span + 1
    q = n
    while not isprime(q): q += 1
    assert span <= (20 * q + 1) * (n - 1) + 10 * (q - 1) and q < 2 * n    # Bertrand; section 3 scaling
    assert span <= 41 * n * n and M <= 168 * n * n * p ** 3 == 6048 * p ** 5   # M <= 168 n^2 p^3 = 6048 p^5
    m = M ** 0.5
    assert t >= m ** 0.8 / 6 / 6048 ** 0.4 * (1 - 1 / p)                   # t >= p^2(1-1/p)/6, m^{4/5} <= 6048^{2/5} p^2
    rng = random.Random(530 * 1000 + p)
    analyse(p, 'arith', W, S, list(range(t)), Dp, Q, out)
    analyse(p, 'rand', W, S, sorted(rng.sample(range(Delta + 1), t)), Dp, Q, out)   # same range as log
    analyse(p, 'sidon', W, S, mian_chowla(t), Dp, Q, out)
    print(f"  field F_{p}^3 = F_{p}[T]/(T^3-{ca}T-{cb}); class L asserted; zero strays asserted", flush=True)


if __name__ == '__main__':
    t0 = time.time()
    out = []
    for p in map(int, sys.argv[1:]):
        run(p, out)
        print(f"  [{time.time() - t0:.1f}s]", file=sys.stderr, flush=True)
    assert len({o['kind'] for o in out}) >= 4
    print(f"all rows asserted: {len(out)} rows, zero strays on {sum(o['kind'] == 'log' for o in out)} construction rows")
