"""HEAVYDENSE checker (Erdos #530, P1h): exact core loads of block layouts Q*u_b + D'[S_b].

Usage: python3 -IB heavydense.py p [p ...]      (stdout deterministic; timings to stderr)

For each prime p: n = 6p offsets D' (the CHAIN2/BOUND ruler, Sidon incl. doubles), Q = 4 span(D') + 3,
the CHAIN2 packing S_{a,b} (p^2 index 6-sets, pairwise sharing <= 1 index), and several base choices u:
  arith   u_b = b                       (Delta = t-1)
  rand4   t distinct uniform in [0,4t)  (seeded)
  randsq  t distinct uniform in [0,t^2/2)
  sidon   greedy Sidon sequence (Mian-Chowla)
X = all wheel sites.  For each row it computes, exactly:
  P   = sum_i c_i(c_i-1)  (ordered same-column pairs, c_i = #wheels using index i)
  U   = #distinct nonzero base differences u_A - u_C over same-column pairs  (<= 2 Delta)
  E2  = sum_delta r(delta)^2,  r(delta) = #same-column ordered pairs with base difference delta
  the additive four-sets inside X, split into those with / without a pair inside one wheel,
  every site's load (four-sets of X through it).
and asserts HEAVYDENSE Lemma 1-3:
  (L1) 8 * #(four-sets with no in-wheel pair) >= E2 - 3P >= P^2/U - 3P
  (L2) avg load >= (P^2/U - 3P) / (2|X|)    and max load >= avg
  (L3) if |X| >= 2n and |X|^2 >= 24 n Delta then 128 * #strays * n^2 * Delta >= |X|^4,
       i.e. avg = 4 #strays/|X| >= |X|^3/(32 n^2 Delta), checked in exact integers; and
       128 M > 96 n^2 Delta, so this exceeds (3/128)|X|^3/M   (M := Q*Delta + span + 1 >= max site)
Also (HEAVYDENSE section 4.1, cx-north-wren 64851): the disjoint-line packing S_a = {6a..6a+5} with bases
a+1 outside the Q-separated class has X Sidon incl. doubles (no four-sets), t = p = Theta(m); and the
section 3 constants c0 < 0.484, kappa < 5.88, kappa' < 5.94 (final), kappa'_ord < 1.0.
Loads here are stray loads: four-sets of X with no two sites in one wheel (none is designed, and no
edge inside a wheel kills one).
"""
import itertools, random, sys, time
from collections import Counter, defaultdict
if not __debug__: raise RuntimeError("run with assertions enabled")


def isprime(x):
    return x >= 2 and all(x % d for d in range(2, int(x ** 0.5) + 1))


def ruler(n):
    q = n
    while not isprime(q): q += 1
    return [(20 * q + 1) * i + 10 * (i * i % q) for i in range(n)]


def sidon_incl_doubles(X):
    s = [a + b for a, b in itertools.combinations_with_replacement(X, 2)]
    return len(s) == len(set(s))


def mian_chowla(t):
    A, D = [], set()
    x = 0
    while len(A) < t:
        nd = {x - a for a in A}
        if not (nd & D) and len(nd) == len(A):
            D |= nd; A.append(x)
        x += 1
    return A


def bases(kind, t, rng):
    if kind == 'arith': return list(range(t))
    if kind == 'rand4': return sorted(rng.sample(range(4 * t), t))
    if kind == 'randsq': return sorted(rng.sample(range(t * t // 2), t))
    if kind == 'sidon': return mian_chowla(t)
    raise ValueError(kind)


def row(p, kind, rng):
    n = 6 * p
    Dp = ruler(n); span = Dp[-1]
    assert sidon_incl_doubles(Dp)
    Q = 4 * span + 3
    assert Q > 4 * span and Q >= n * n
    S = [tuple(6 * ((a + b * k) % p) + k for k in range(6)) for a in range(p) for b in range(p)]
    t = len(S)
    assert all(len(set(A) & set(B)) <= 1 for A, B in itertools.combinations(S, 2))
    u = bases(kind, t, rng); u = [x - min(u) for x in u]; assert len(set(u)) == t
    Delta = max(u) - min(u)
    M = Q * Delta + span + 1
    site = {}                                   # value -> (block, index)
    for b, Sb in enumerate(S):
        for i in Sb:
            v = Q * u[b] + Dp[i] + 1
            assert v not in site; site[v] = (b, i)
    X = sorted(site); N = len(X)
    assert 1 <= X[0] and X[-1] <= M
    # columns
    col = defaultdict(list)
    for b, Sb in enumerate(S):
        for i in Sb: col[i].append(u[b])
    P = sum(len(c) * (len(c) - 1) for c in col.values())
    r = Counter()
    for c in col.values():
        for a, b in itertools.permutations(c, 2): r[a - b] += 1
    assert sum(r.values()) == P and 0 not in r
    U = len(r); assert U <= 2 * Delta
    E2 = sum(v * v for v in r.values())
    # exact additive four-sets inside X
    by_sum = defaultdict(list)
    for a, b in itertools.combinations(X, 2): by_sum[a + b].append((a, b))
    load = Counter(); nq = nsb = 0
    for prs in by_sum.values():
        for (a, b), (c, d) in itertools.combinations(prs, 2):
            nq += 1
            q = (a, b, c, d)
            blk = [site[v][0] for v in q]
            if len(set(blk)) == 4:
                nsb += 1
                for v in q: load[v] += 1         # stray load: four-sets of X with no in-wheel pair
    # every four-set is a sum relation whose offset part vanishes: indices pair up (Q > 2 span, D' Sidon)
    tot = sum(load.values()); assert tot == 4 * nsb
    avg = tot / N; mx = max(load[v] for v in X)
    lb = P * P / U - 3 * P if U else 0                              # P = U = 0: zero bound
    assert 8 * nsb >= E2 - 3 * P, (nsb, E2, P)                      # (L1)
    assert E2 * U >= P * P                                           # Cauchy-Schwarz
    assert tot >= lb / 2 and mx >= avg                               # (L2)
    hyp = N >= 2 * n and N * N >= 24 * n * Delta
    if hyp: assert P >= 12 * Delta                                   # so P^2/U - 3P >= P^2/(4 Delta)
    l3 = N ** 3 / (32 * n * n * Delta) if Delta else float('inf')   # paper's Lemma 3 bound
    if hyp: assert 128 * nsb * n * n * Delta >= N ** 4, (nsb, n, Delta, N)   # (L3), exact integers
    if hyp: assert 128 * M > 3 * 32 * n * n * Delta                  # so |X|^3/(32n^2 Delta) > (3/128)|X|^3/M
    print(f"p={p:2d} n={n:3d} t={t:3d} u={kind:6s} Delta={Delta:6d} Q={Q} M={M}: |X|={N} P={P} U={U} E2={E2} "
          f"quads={nq} (no in-wheel pair {nsb}) avg load={avg:.3f} max load={mx} "
          f"L2 bound={max(lb, 0) / (2 * N):.3f} L3 {'bound=%.3f' % l3 if hyp else 'n/a'}", flush=True)
    return dict(p=p, kind=kind, avg=avg, mx=mx, lb=lb / (2 * N), hyp=hyp)


def disjoint_lines(p):
    n = 6 * p
    Dp = ruler(n)
    X = [Dp[i] + 1 + i // 6 for i in range(n)]                     # bases beta_a = a+1 on lines S_a
    assert len(set(X)) == n and sidon_incl_doubles(X)
    M = max(X); m = M ** 0.5
    print(f"disjoint lines p={p:2d}: n={n} t={p} M={M} t/m={p / m:.4f}: X Sidon incl. doubles (P=U=0, no four-sets)")


def constants():
    c0 = (32 / (36 * 30 ** 0.5)) ** 0.4
    kap = (128 / 3 * 1024) ** (1 / 3) / 6; kapo = (128 / 3) ** (1 / 3) / 6
    kp = (128 / 3 * 1056) ** (1 / 3) / 6; kpo = (128 / 3 * 5) ** (1 / 3) / 6
    assert c0 < 0.484 and kap < 5.88 and kapo < 0.59 and kp < 5.94 and kpo < 1.0
    # T5 + 4 T3 <= 1056 L^3 (final: 1024L^3 + 32L^2), <= 5 L^3 (ordinary: L^3 + 4L^2), L >= 1
    assert all(1024 * L ** 3 + 4 * 8 * L ** 2 <= 1056 * L ** 3 and L ** 3 + 4 * L ** 2 <= 5 * L ** 3 for L in range(1, 100))
    print(f"constants: c0={c0:.8f}<0.484 kappa={kap:.4f} kappa_ord={kapo:.4f} kappa'={kp:.4f} kappa'_ord={kpo:.4f}")


if __name__ == '__main__':
    t0 = time.time()
    constants()
    out = []
    for p in map(int, sys.argv[1:]):
        assert isprime(p) and p >= 7
        rng = random.Random(530 * 1000 + p)
        for kind in ('arith', 'rand4', 'randsq', 'sidon'):
            out.append(row(p, kind, rng))
            print(f"  [{time.time() - t0:.1f}s]", file=sys.stderr, flush=True)
    assert len({o['kind'] for o in out}) >= 3
    for p in sorted(set(map(int, sys.argv[1:])) | {31, 61}):
        disjoint_lines(p)
    print(f"all rows asserted: (L1) (L2) on {len(out)} rows, (L3) on {sum(o['hyp'] for o in out)} rows")
