#!/usr/bin/env python3
"""Exact checks for the section "Beyond 2/(3*sqrt 3)" of experiments/erdos530/NOTES.md.

Same map as check.py: theta, eta independent uniform on [0,1),
  x_a = a*m*theta + eta,  B = {a : frac(x_a) < 1/2},  phi(a) = floor(x_a) mod m.
A finite set C of integers "collides" if C is inside B and phi is constant on C.

Part A  (two-moment LP): N - C(N,2) is the best lower bound for 1{N>=1} that is
        linear in N and C(N,2), and the moment LP at c = 3/4 has value 4/9.
Part B  (k-term collisions, exact rational integration over theta and eta):
        P(C collides) for C = {0, d, ..., (L-1)d} equals 1/(4(L-1)m) for every
        d, m tested; for other triples it depends on the shape of C.
Part C  (direction 1): on explicit sets, the number of extra elements that can be
        kept beyond one per fibre is at most the number of distinct positive
        differences of colliding pairs; empirical mean vs the bound |(A-A)+|/m.
Part D  (direction 2): for A = [n], the 4-term Bonferroni bound has negative
        expectation for n >= 225 when m = floor(3n/4) (one giant fibre w.p. 1/(16mn)).
Runs offline: python3 check_beyond.py   (stdlib only)
"""
from fractions import Fraction as F
from math import floor, comb
import itertools, random

HALF = F(1, 2)


def frac(x):
    return x - floor(x)


# ---------------- Part A ----------------
def part_a():
    print("Part A: two-moment LP")
    # (alpha, beta) = (1, 1) is feasible for the dual: k - C(k,2) <= [k>=1]
    for k in range(0, 200):
        assert k - comb(k, 2) <= (1 if k >= 1 else 0)
    # no linear bound alpha*N - beta*C(N,2) <= 1{N>=1} beats it at any
    # moment point with mu1 >= 2*mu2: primal p2 = mu2, p1 = mu1 - 2 mu2 attains mu1 - mu2.
    for c in [F(1, 2), F(3, 4), F(1), F(2), F(3)]:
        mu1 = 1 / (2 * c)           # E N per label: (n/2)/m with m = c n
        mu2 = 1 / (8 * c * c)       # E C(N,2) per label: (n^2/2)/(4 m) / m
        p2, p1 = mu2, mu1 - 2 * mu2
        if p1 < 0:
            print(f"  c={c}: mu1 < 2 mu2, LP point not of this form")
            continue
        assert p1 * 1 + p2 * 2 == mu1 and p2 * 1 == mu2
        primal = p1 + p2
        dual = mu1 - mu2
        assert primal == dual
        print(f"  limit c={c}: mu1={mu1}, mu2={mu2}, LP min #nonempty per label = {primal}")
    # exact finite moments per uniformly sampled label: mu1 = n/(2m), mu2 = n(n-1)/(8m^2)
    # (pair collision prob 1/(4m), Part B with L=2). Check LP hypotheses for m = floor(3n/4).
    for n in range(4, 3001):
        m = (3 * n) // 4
        mu1, mu2 = F(n, 2 * m), F(n * (n - 1), 8 * m * m)
        assert mu2 == F(comb(n, 2), 4 * m) / m
        assert mu2 >= 0 and mu1 >= 2 * mu2 and mu1 - mu2 <= 1
        p2, p1, p0 = mu2, mu1 - 2 * mu2, 1 - mu1 + mu2
        assert min(p0, p1, p2) >= 0 and p0 + p1 + p2 == 1 and p1 + 2 * p2 == mu1
    for n in (100, 1000, 10**4, 10**6):
        m = (3 * n) // 4
        mu1, mu2 = F(n, 2 * m), F(n * (n - 1), 8 * m * m)
        print(f"  exact n={n}, m={m}: mu2={float(mu2):.6f} (limit 2/9={2/9:.6f}), "
              f"LP value {float(mu1 - mu2):.6f} (limit 4/9={4/9:.6f})")
    print("  exact moments n(n-1)/(8m^2) satisfy mu2>=0, mu1>=2mu2, mu1-mu2<=1 for m=floor(3n/4), 4<=n<=3000  OK")
    print("  at c=3/4 the LP value 4/9 times |S|/sqrt(n) -> 2/(3 sqrt 3); LP optimal (primal=dual)")


# ---------------- Part B ----------------
def collide_set(C, m, th, eta):
    xs = [c * m * th + eta for c in C]
    if any(frac(x) >= HALF for x in xs):
        return False
    f0 = floor(xs[0])
    return all((floor(x) - f0) % m == 0 for x in xs)


def eta_measure(C, m, th):
    pts = {F(0), F(1)}
    for c in C:
        for h in (F(0), HALF):
            pts.add(frac(h - c * m * th))
    pts = sorted(pts)
    return sum((r - l) for l, r in zip(pts, pts[1:])
               if collide_set(C, m, th, (l + r) / 2))


def theta_breakpoints(coeffs, m):
    pts = {F(0), F(1)}
    for c in coeffs:
        c = abs(c)
        if c:
            for k in range(2 * c * m + 1):
                pts.add(F(k, 2 * c * m))
    return sorted(pts)


def prob_set(C, m):
    """Exact P(C collides). eta_measure is linear in theta between points where
    two eta-breakpoints meet, (c-c')*m*theta in (1/2)Z, or one hits 0
    (c*m*theta in (1/2)Z); linearity is asserted on every piece."""
    coeffs = set(C) | {a - b for a in C for b in C}
    pts = theta_breakpoints(coeffs, m)
    tot = F(0)
    for l, r in zip(pts, pts[1:]):
        q1, q2, q3 = (eta_measure(C, m, l + (r - l) * F(k, 4)) for k in (1, 2, 3))
        assert q1 + q3 == 2 * q2, (C, m, l, r)
        tot += (r - l) * q2
    return tot


def part_b():
    print("Part B: exact collision probabilities of sets C (with phase eta)")
    print("  L-term APs {0,d,...,(L-1)d}: m*P should be 1/(4(L-1))")
    for L in (2, 3, 4):
        for d in (1, 2, 3):
            for m in (2, 3, 5):
                C = [i * d for i in range(L)]
                p = prob_set(C, m)
                assert m * p == F(1, 4 * (L - 1)), (C, m, p)
        print(f"    L={L}: m*P = {F(1, 4 * (L - 1))} for d in 1..3, m in 2,3,5  OK")
    print("  other triples {0,d1,d2}: m*P and m^2*P (shape dependent)")
    print("     m   d1  d2        m*P      m^2*P")
    for m in (3, 5):
        for (d1, d2) in [(1, 3), (1, 4), (2, 3), (2, 5), (3, 7), (1, 5)]:
            p = prob_set([0, d1, d2], m)
            print(f"    {m:2d}  {d1:3d} {d2:3d}  {str(m * p):>9}  {str(m * m * p):>9}")


# ---------------- Part C ----------------
def fibres(A, m, th, eta):
    fib = {}
    for a in A:
        x = a * m * th + eta
        if frac(x) < HALF:
            fib.setdefault(floor(x) % m, []).append(a)
    return fib


def is_sidon(K):
    seen = {}
    K = sorted(K)
    for i, a in enumerate(K):
        for b in K[i:]:
            s = a + b
            if s in seen:
                return False
            seen[s] = 1
    return True


def max_extra_bruteforce(fib_lists, cap=18):
    """Largest Sidon set using every listed fibre (one element each at least),
    searched exhaustively over subsets of the small fibres; returns extra count
    or None if too large to search."""
    elems = [a for L in fib_lists for a in L]
    if len(elems) > cap:
        return None
    best = -1
    k0 = len(fib_lists)
    for r in range(len(elems), k0 - 1, -1):
        for sub in itertools.combinations(elems, r):
            ss = set(sub)
            if all(any(a in ss for a in L) for L in fib_lists) and is_sidon(sub):
                return r - k0
    return best


def part_c(seed=3):
    print("Part C: direction 1 (keep more than one element per fibre)")
    rng = random.Random(seed)
    for name, n, m in [("interval", 60, 45), ("interval", 200, 150),
                       ("squares", 60, 45), ("random", 60, 45)]:
        if name == "interval":
            A = list(range(1, n + 1))
        elif name == "squares":
            A = [i * i for i in range(1, n + 1)]
        else:
            A = rng.sample(range(1, 20 * n), n)
        D = {abs(a - b) for a in A for b in A if a != b}
        trials, tot_d = 400, 0
        for _ in range(trials):
            th = F(rng.randrange(10**9), 10**9)
            eta = F(rng.randrange(10**9), 10**9)
            fib = fibres(A, m, th, eta)
            cd = set()
            for L in fib.values():
                for a, b in itertools.combinations(L, 2):
                    cd.add(abs(a - b))
            tot_d += len(cd)
        print(f"  {name:8s} n={n:3d} m={m:3d}: mean #distinct colliding differences "
              f"= {tot_d / trials:.3f}, bound |(A-A)+|/m = {len(D) / m:.3f}")
    # brute-force sanity of the lemma on tiny instances (all fibres, not only t+S)
    viol = 0
    for _ in range(300):
        A = rng.sample(range(1, 40), 9)
        m = rng.choice([2, 3, 4])
        th = F(rng.randrange(1000), 1000)
        eta = F(rng.randrange(1000), 1000)
        fib = [L for L in fibres(A, m, th, eta).values()]
        # restrict to a Sidon-mod-m label set is not needed for the lemma's
        # inequality: extra <= #distinct colliding differences holds for any
        # Sidon K that meets each kept fibre; test it on fibres forming a
        # Sidon one-per-fibre set when such exists.
        ex = max_extra_bruteforce(fib)
        if ex is None or ex < 0:
            continue
        cd = {abs(a - b) for L in fib for a, b in itertools.combinations(L, 2)}
        if ex > len(cd):
            viol += 1
    assert viol == 0
    print("  brute force on 300 tiny instances: extra <= #distinct colliding differences  OK")


# ---------------- Part D ----------------
def part_d(seed=4):
    print("Part D: direction 2 (higher Bonferroni) fails for intervals")
    # identity: sum_{j=1}^{2k} (-1)^(j+1) C(N,j) = 1 - C(N-1,2k) for N >= 1
    for N in range(1, 60):
        for k in (1, 2, 3):
            assert sum((-1) ** (j + 1) * comb(N, j) for j in range(1, 2 * k + 1)) == 1 - comb(N - 1, 2 * k)
    print("  identity sum_{j<=2k} (-1)^(j+1) C(N,j) = 1 - C(N-1,2k)  OK (N<60, k<=3)")
    # event: theta < 1/(4mn), frac(eta) < 1/4  =>  A=[n] is one fibre of B
    rng = random.Random(seed)
    for n, m in [(20, 15), (60, 45), (200, 150)]:
        for _ in range(200):
            th = F(rng.randrange(1, 10**6), 10**6) / (4 * m * n)
            eta = F(rng.randrange(10**6), 10**6) / 4
            fib = fibres(range(1, n + 1), m, th, eta)
            assert len(fib) == 1 and len(next(iter(fib.values()))) == n
    print("  theta<1/(4mn), eta<1/4 => [n] is a single fibre of size n  OK (600 exact samples)")
    # the event has probability 1/(16mn); E[Bonf4]/|S| <= 1 - C(n-1,4)/(16 m^2 n)
    for n in (100, 1000, 10**4, 10**5, 10**6):
        m = (3 * n) // 4
        r = F(comb(n - 1, 4), 16 * m * m * n)
        print(f"    n={n:8d} m={m:8d}: C(n-1,4)/(16 m^2 n) = {float(r):.4g}  "
              f"(E[4-term bound] <= |S|*(1 - this){'  < 0' if r > 1 else ''})")
    # exact threshold for m = floor(3n/4)
    ratio = lambda n: F(comb(n - 1, 4), 16 * ((3 * n) // 4) ** 2 * n)
    assert ratio(217) == F(1633355, 1687392) and ratio(217) < 1
    assert ratio(224) <= 1 and ratio(225) > 1
    assert all(ratio(n) > 1 for n in range(225, 5000))
    f = lambda n: F((n - 1) * (n - 2) * (n - 3) * (n - 4), 216 * n ** 3)
    assert f(226) > 1 and f(225) <= 1
    assert all(ratio(n) >= f(n) for n in range(5, 5000))
    assert all(f(n + 1) > f(n) for n in range(4, 5000))
    print("  m=floor(3n/4): ratio(217)=1633355/1687392<1, ratio(224)<=1, ratio(n)>1 for 225<=n<5000;")
    print("    ratio>=f(n)=(n-1)(n-2)(n-3)(n-4)/(216n^3), f increasing, f(226)>1  OK")
    # moment form: E C(N_s,4) >= C(n,4)/(16 m^2 n) per uniformly sampled label
    for n in (1000, 10**4, 10**5):
        m = (3 * n) // 4
        print(f"    n={n}: C(n,4)/(16 m^2 n) = {float(F(comb(n, 4), 16 * m * m * n)):.4g}")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    print("ALL CHECKS PASSED")
