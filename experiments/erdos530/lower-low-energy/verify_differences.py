#!/usr/bin/env python3
"""Independent check of differences.md (t-fab2549a46), written for t-9451c3a3b5.

Stdlib only, exact rational arithmetic (fractions.Fraction and exact Q(sqrt3)).
Does not import check_differences.py.  Run from the repository root:

    python3 -B experiments/erdos530/lower-low-energy/verify_differences.py

Sections
  1. the limiting constant 2/(3*sqrt3) + 1/(9*sqrt3 + 6C), derived in Q(sqrt3)
  2. the finite numbers at N = 10^6 (q = 863) and convergence of the finite bound
  3. energy identity and the weighted Cauchy-Schwarz bound (4), exact, random sets
  4. Ruzsa's cyclic Sidon template (brute-force Sidon check)
  5. full enumeration of Park's prime-field model on explicit low-energy sets:
     every lift is Sidon, (3) holds for every compression and gap, the pointwise
     Gamma inequality holds, and the exact mean lift size is >= bound (2)
  6. the two families of differences.md (2-adic example, A_k)
"""
import itertools
import math
import random
from fractions import Fraction as F

FAIL = []


def check(cond, msg):
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAIL.append(msg)


# ---------------------------------------------------------------- 1. constant
class Q3:
    """a + b*sqrt(3) with rational a, b."""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(s, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return Q3(s.a + o.a, s.b + o.b)

    __radd__ = __add__

    def __neg__(s):
        return Q3(-s.a, -s.b)

    def __sub__(s, o):
        return s + (-(o if isinstance(o, Q3) else Q3(o)))

    def __rsub__(s, o):
        return Q3(o) - s

    def __mul__(s, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return Q3(s.a * o.a + 3 * s.b * o.b, s.a * o.b + s.b * o.a)

    __rmul__ = __mul__

    def inv(s):
        n = s.a * s.a - 3 * s.b * s.b
        return Q3(s.a / n, -s.b / n)

    def __truediv__(s, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return s * o.inv()

    def __rtruediv__(s, o):
        return Q3(o) / s

    def __eq__(s, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return s.a == o.a and s.b == o.b

    def val(s):
        return float(s.a) + float(s.b) * math.sqrt(3)


SQ3 = Q3(0, 1)


def limit_coefficient(C):
    """Limit of (2)/sqrt N with b/sqrtN -> z, m/N -> z^2, R/N^2 -> 1/2,
    and the denominator of (4) bounded by 3 + C*N^(5/2)/(b*N^2) -> 3 + C/z."""
    z = SQ3 / 2
    mu = z * z  # m/N
    first = z / (2 * mu)  # b*N/(2m)/sqrtN
    second = z * F(1, 2) / (4 * mu * mu)  # b*R/(4m^2)/sqrtN
    third = second / (3 + C / z)  # b/(4m^2)*R/(3 + 2C/sqrt3)
    return first - second + third


for C in [F(1, 10), 1, 2, 14, 100, F(355, 113)]:
    lhs = limit_coefficient(C)
    rhs = 2 / (3 * SQ3) + 1 / (9 * SQ3 + 6 * C)
    check(lhs == rhs, f"limit coefficient at C={C} equals 2/(3sqrt3)+1/(9sqrt3+6C) exactly")
check(limit_coefficient(0 * 1) - Q3(0) == 2 / (3 * SQ3) + F(1, 1) / (9 * SQ3),
      "C=0 form consistent")
v14 = (2 / (3 * SQ3) + 1 / (9 * SQ3 + 84)).val()
print(f"     coefficient at C=14: {v14:.10f}")
check(abs(v14 - 0.39494150) < 5e-9, "C=14 coefficient is 0.39494150...")
check(limit_coefficient(F(1, 2)).val() > 2 / (3 * math.sqrt(3)), "gain is positive")


# --------------------------------------------------------- 2. finite numbers
def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def finite_bound(N, q, E):
    """Bound (2) with (4) inserted; exact Fraction.  m = q(q-1), b = q-1."""
    m, b = q * (q - 1), q - 1
    R = F(N * (N - 1), 2)
    S = R / (3 + F(E - 2 * N * N + N, b * N * (N - 1)))
    return b * (F(N, 2 * m) - R / (4 * m * m) + S / (4 * m * m))


def park_bound(N, q):
    m, b = q * (q - 1), q - 1
    return F(2 * m * b * N - b * N * (N - 1) // 2, 4 * m * m)


N = 10 ** 6
pb = park_bound(N, 863)
b14 = finite_bound(N, 863, 14 * 10 ** 15)
b100 = finite_bound(N, 863, 100 * 10 ** 15)
print(f"     N=1e6, q=863: Park {float(pb):.6f}, C=14 {float(b14):.6f}, C=100 {float(b100):.6f}")
check(math.ceil(pb) == 385 and abs(float(pb) - 384.6676) < 1e-4, "Park's bound at q=863 is 384.6676.. -> 385")
check(math.ceil(b14) == 395 and abs(float(b14) - 394.7880) < 1e-4, "C=14 finite bound 394.7880.. -> 395")
check(math.ceil(b100) == 387 and abs(float(b100) - 386.3037) < 1e-4, "C=100 finite bound 386.3037.. -> 387")
check(863 * 862 == 743906 and is_prime(863), "q=863 prime, m=743906")
# E = C N^(5/2) with N = 10^6 is an integer (N^(1/2) = 1000).

# convergence of the finite bound with the least prime q >= sqrt(3N)/2
for C in [2, 14]:
    lim = (2 / (3 * SQ3) + F(1, 1) / (9 * SQ3 + 6 * C)).val()
    rows = []
    for e in [4, 6, 8, 10, 12]:
        N = 10 ** e
        q = math.isqrt(3 * N) // 2
        while not (is_prime(q) and 4 * q * q >= 3 * N):
            q += 1
        E = C * N * N * math.isqrt(N) if e % 2 == 0 else None
        val = float(finite_bound(N, q, E)) / math.sqrt(N)
        rows.append((e, q, val))
    print(f"     C={C}: limit {lim:.6f}; " + ", ".join(f"N=1e{e}: {v:.6f}" for e, _, v in rows))
    check(abs(rows[-1][2] - lim) < 2e-3 and abs(rows[-1][2] - lim) < abs(rows[0][2] - lim),
          f"finite bound/sqrtN approaches the limit at C={C}")


# ------------------------------------------- 3. energy identity, bound (4)
def energy(A):
    cnt = {}
    for a in A:
        for b in A:
            cnt[a + b] = cnt.get(a + b, 0) + 1
    return sum(v * v for v in cnt.values())


def diff_mult(A):
    r = {}
    for x, y in itertools.combinations(sorted(A), 2):
        r[y - x] = r.get(y - x, 0) + 1
    return r


def w(b, r):
    return min(F(1, 3), F(b, b + r - 1))


rng = random.Random(530)
ok_id = ok4 = True
for trial in range(300):
    N = rng.randint(2, 25)
    A = rng.sample(range(rng.randint(N, 4 * N + 10)), N)
    r = diff_mult(A)
    R = N * (N - 1) // 2
    E = energy(A)
    ok_id &= sum(r.values()) == R and E == N * N + 2 * sum(v * v for v in r.values())
    for b in [1, 2, 3, 5, 8]:
        lhs = sum(v * w(b, v) for v in r.values())
        mid = F(R) / (3 + F(sum(v * (v - 1) for v in r.values()), b * R))
        rhs = F(R) / (3 + F(E - 2 * N * N + N, b * N * (N - 1)))
        ok4 &= lhs >= mid and mid == rhs and all(w(b, v) >= F(1) / (3 + F(v - 1, b)) for v in r.values())
check(ok_id, "sum r_d = R and E(A) = N^2 + 2 sum r_d^2 on 300 random sets")
check(ok4, "inequality (4) and its rewriting hold exactly on 300 random sets x 5 values of b")


# ------------------------------------------------ 4. Ruzsa template
def primitive_root(q):
    for g in range(2, q):
        if len({pow(g, i, q) for i in range(q - 1)}) == q - 1:
            return g
    return 1


def ruzsa(q):
    m = q * (q - 1)
    g = primitive_root(q)
    S = []
    for i in range(q - 1):
        y = pow(g, i, q)
        x = next(x for x in range(m) if x % (q - 1) == i and x % q == y)
        S.append(x)
    return m, sorted(S)


def sidon_mod(S, m):
    seen = set()
    for i, a in enumerate(S):
        for c in S[i:]:
            s = (a + c) % m
            if s in seen:
                return False
            seen.add(s)
    return True


def sidon(S):
    S = sorted(S)
    seen = set()
    for i, a in enumerate(S):
        for c in S[i:]:
            if a + c in seen:
                return False
            seen.add(a + c)
    return True


for q in [2, 3, 5, 7, 11, 13]:
    m, S = ruzsa(q)
    check(len(S) == q - 1 and sidon_mod(S, m), f"Ruzsa set for q={q}: size {q-1} Sidon in Z/{m} (multiset sums)")


# ------------------------------- 5. exact enumeration of Park's field model
def enumerate_model(A, q, P):
    """Enumerate all (u, v) in F_P^2 and all translates t of the Ruzsa set
    mod m = q(q-1).  Returns exact mean lift size, bound (2), and flags."""
    m, S = ruzsa(q)
    b = len(S)
    L = P // (2 * m)
    assert L >= 1 and max(A) - min(A) < P
    N = len(A)
    R = N * (N - 1) // 2
    r = diff_mult(A)
    h = F(L, P)
    bound = b * (N * h - R * h * h + h * h * sum(v * w(b, v) for v in r.values()))
    total = F(0)
    all_sidon = ok3 = okG = okH = True
    sumH = 0
    sumGamma = 0
    doubled = big = 0
    for u in range(P):
        for v in range(P):
            fib = {}
            for x in A:
                y = (u * x + v) % P
                if y < m * L:
                    fib.setdefault(y % m, []).append(x)
            H = len(fib)
            Gamma = sum((len(f) - 1) * (len(f) - 2) // 2 for f in fib.values())
            sumH += H
            sumGamma += Gamma
            big += any(len(f) >= 3 for f in fib.values())
            # n_d, c_d for this compression
            n_d, c_d = {}, {}
            for f in fib.values():
                for x, y in itertools.combinations(sorted(f), 2):
                    c_d[y - x] = c_d.get(y - x, 0) + 1
                if len(f) == 2:
                    d = abs(f[1] - f[0])
                    n_d[d] = n_d.get(d, 0) + 1
            okG &= Gamma >= sum(w(b, r[d]) * (c_d[d] - n_d.get(d, 0)) for d in c_d)
            # translates
            hit = {d: 0 for d in n_d}
            for t in range(m):
                sel = [(j + t) % m for j in S]
                lift = []
                used_gaps = set()
                for j in sel:
                    if j in fib:
                        f = sorted(fib[j])
                        lift.append(f[0])
                        if len(f) == 2:
                            d = f[1] - f[0]
                            if d not in used_gaps:
                                used_gaps.add(d)
                                lift.append(f[1])
                for d in used_gaps:
                    hit[d] += 1
                doubled += bool(used_gaps)
                if not sidon(lift):
                    all_sidon = False
                total += len(lift)
            for d in n_d:
                # (3): Pr_t(X_d > 0) >= (b/m) n_d w_b(r_d)
                ok3 &= F(hit[d], m) >= F(b, m) * n_d[d] * w(b, r[d])
    mean = total / (P * P * m)
    okH = F(sumH, P * P) == m * (N * h - R * h * h) + F(sumGamma, P * P)
    return mean, bound, all_sidon, ok3, okG, okH, (doubled, big), energy(A)


def sidon_union(rng, P, N):
    """Union of a random greedy Sidon set and a random translate of it."""
    base = []
    for x in rng.sample(range(P // 3), P // 3):
        if sidon(base + [x]):
            base.append(x)
        if len(base) == N // 2:
            break
    t = rng.randint(1, P // 2)
    return sorted(set(base) | {x + t for x in base if x + t < P - 1})


tests = []
rng = random.Random(9451)
P = 41  # q = 5: m = 20, b = 4, L = 1
for k in range(3):
    tests.append(("random subset of [0,41)", 5, P, sorted(rng.sample(range(P - 1), 8))))
tests.append(("Sidon union", 5, P, sidon_union(rng, P, 8)))
tests.append(("random 6 of 2D progression a+9b", 5, P,
              sorted(rng.sample([a + 9 * bb for a in range(4) for bb in range(4)], 6))))
P = 13  # q = 3: m = 6, b = 2, L = 1
tests.append(("random subset of [0,13)", 3, P, sorted(rng.sample(range(P - 1), 6))))
tests.append(("2D progression a+4b subset", 3, P,
              sorted(rng.sample([a + 4 * bb for a in range(3) for bb in range(3)], 6))))
P = 29  # q = 3: m = 6, b = 2, L = 2
tests.append(("random subset of [0,29), L=2", 3, P, sorted(rng.sample(range(P - 1), 9))))
tests.append(("Sidon union, L=2", 3, P, sidon_union(rng, P, 8)))
P = 83  # q = 5: m = 20, b = 4, L = 2
tests.append(("random subset of [0,83), L=2", 5, P, sorted(rng.sample(range(P - 1), 10))))
tests.append(("random 9 of 2D progression a+17b, L=2", 5, P,
              sorted(rng.sample([a + 17 * bb for a in range(4) for bb in range(4)], 9))))
P = 61  # q = 3: m = 6, b = 2, L = 5 (fibres of size >= 3 occur)
tests.append(("random subset of [0,61), L=5", 3, P, sorted(rng.sample(range(P - 1), 12))))
tests.append(("Sidon union, L=5", 3, P, sidon_union(rng, P, 12)))
tests.append(("random 12 of 2D progression a+11b, L=5", 3, P,
              sorted(rng.sample([a + 11 * bb for a in range(5) for bb in range(5)], 12))))
P = 127  # q = 5: m = 20, b = 4, L = 3
tests.append(("random subset of [0,127), L=3", 5, P, sorted(rng.sample(range(P - 1), 14))))
tests.append(("Sidon union, L=3", 5, P, sidon_union(rng, P, 14)))
tests.append(("random 14 of 2D progression a+23b, L=3", 5, P,
              sorted(rng.sample([a + 23 * bb for a in range(5) for bb in range(5)], 14))))

for name, q, P, A in tests:
    mean, bound, s_ok, ok3, okG, okH, (dbl, big), E = enumerate_model(A, q, P)
    print(f"     {name}: A={A} N={len(A)} E={E} P={P} q={q} L={P // (2 * q * (q - 1))}: "
          f"mean lift {float(mean):.4f} >= bound {float(bound):.4f}; "
          f"lifts with a doubled fibre {dbl}, compressions with a fibre of size>=3 {big}")
    if P // (2 * q * (q - 1)) >= 2:
        check(dbl > 0, f"{name}: the doubling step is exercised")
    if P // (2 * q * (q - 1)) >= 3:
        check(big > 0, f"{name}: fibres of size >= 3 occur")
    check(s_ok, f"{name}: every lift (all u,v,t) is Sidon")
    check(ok3, f"{name}: (3) holds for every compression and every gap")
    check(okG, f"{name}: Gamma >= sum_d w_b(r_d)(c_d - n_d) pointwise")
    check(okH, f"{name}: E H = m(Nh - Rh^2) + E Gamma exactly")
    check(mean >= bound, f"{name}: exact mean lift >= bound (2)")

# the doubling rule is sharp: two fibres with the same gap break Sidon
check(not sidon([0, 1, 3, 7, 8, 17]) and sidon([0, 1, 3, 7, 17]),
      "P=43 example: {0,1,3,7,17} Sidon, doubling all three gives 0+8=1+7")


# ------------------------------------------------------------- 6. families
def two_adic(n):
    l = int(n ** 0.9)
    return l, list(range(1, l + 1)) + [3 * l * 2 ** i for i in range(n)]


ok = True
for n in [4, 8, 16, 30]:
    l, A = two_adic(n)
    r = diff_mult(A)
    iso = set(A[l:])
    for x, y in itertools.combinations(sorted(A), 2):
        if x in iso or y in iso:
            ok &= r[y - x] == 1
check(ok, "2-adic example: every difference involving an isolated point is simple")

ok = True
for k in range(2, 7):
    L = k * k
    A = [2 * L * 2 ** i + j for i in range(k) for j in range(L)]
    N = len(A)
    ok &= N == k ** 3
    ok &= energy(A) * 3 == (2 * k * k - k) * (2 * L ** 3 + L)
    ok &= len(diff_mult(A)) == L - 1 + k * (k - 1) // 2 * (2 * L - 1)
    if k <= 4:  # the map 2L 2^i + j -> iL + j preserves equal pair sums
        img = {2 * L * 2 ** i + j: i * L + j for i in range(k) for j in range(L)}
        sums = {}
        for x, y in itertools.combinations_with_replacement(A, 2):
            sums.setdefault(x + y, set()).add(img[x] + img[y])
        ok &= all(len(s) == 1 for s in sums.values())
check(ok, "A_k: N=k^3, E formula, |(A-A)+| formula (k=2..6), pair-sum preserving map (k<=4)")

print()
print("ALL CHECKS PASSED" if not FAIL else f"{len(FAIL)} FAILED: {FAIL}")
raise SystemExit(1 if FAIL else 0)
