#!/usr/bin/env python3
"""Exact checks for experiments/erdos530/NOTES.md (Erdős #530, Sidon subsets).

Notation as in NOTES.md: for integers a and m >= 1, theta, eta in [0,1),
  x_a = a*m*theta + eta,  B = {a : frac(x_a) < 1/2},  phi(a) = floor(x_a) mod m.
A pair a != a' "collides" if both lie in B and phi(a) = phi(a').

Part 1 computes the collision probability EXACTLY (rational arithmetic):
  * without the random phase (eta = 0, Bailleul–Riblet's map), as a function
    of theta only; it depends on the pair (e.g. 1/(2m) for a' = 0);
  * with eta uniform and independent: the probability is 1/(4m) for every pair.
Part 2 checks the Freiman property of phi on B with exact rationals.
Part 3 runs the whole construction (Singer set, random theta, eta, t) on
  explicit sets and checks that the output is Sidon, and compares the
  average size with the bound (|S|/m)(n/2 - n(n-1)/(8m)).
Runs offline: python3 check.py   (stdlib only; sympy not needed)
"""
from fractions import Fraction as F
from math import floor, gcd
import itertools, random, sys

HALF = F(1, 2)


def frac(x):
    return x - floor(x)


def collide(a, b, m, th, eta):
    xa, xb = a * m * th + eta, b * m * th + eta
    return (frac(xa) < HALF and frac(xb) < HALF
            and (floor(xa) - floor(xb)) % m == 0)


def breakpoints(coeffs, m):
    """theta in [0,1] where some c*m*theta is a multiple of 1/2."""
    pts = {F(0), F(1)}
    for c in coeffs:
        c = abs(c)
        if c:
            for k in range(2 * c * m + 1):
                pts.add(F(k, 2 * c * m))
    return sorted(pts)


def prob_no_eta(a, b, m):
    """Exact measure of {theta : collide(a,b,m,theta,0)}; the indicator is
    constant between breakpoints of a*m*theta, b*m*theta in (1/2)Z."""
    pts = breakpoints([a, b], m)
    return sum((r - l) for l, r in zip(pts, pts[1:])
               if collide(a, b, m, (l + r) / 2, F(0)))


def eta_measure(a, b, m, th):
    """Exact measure of {eta in [0,1) : collide(a,b,m,th,eta)}; the
    indicator is constant between eta-breakpoints."""
    pts = {F(0), F(1)}
    for c in (a, b):
        base = c * m * th
        for h in (F(0), HALF):
            pts.add(frac(h - base))
    pts = sorted(pts)
    return sum((r - l) for l, r in zip(pts, pts[1:])
               if collide(a, b, m, th, (l + r) / 2))


def prob_with_eta(a, b, m):
    """Exact double integral. eta_measure(theta) is linear between the
    points where two eta-breakpoints meet, i.e. (a-b)*m*theta in (1/2)Z
    (also include a, b themselves to be safe). Linearity is asserted on
    each piece at the 1/4, 1/2, 3/4 points before integrating."""
    pts = breakpoints([a - b, a, b], m)
    tot = F(0)
    for l, r in zip(pts, pts[1:]):
        q1, q2, q3 = (eta_measure(a, b, m, l + (r - l) * F(k, 4)) for k in (1, 2, 3))
        assert q1 + q3 == 2 * q2, (a, b, m, l, r)
        tot += (r - l) * q2
    return tot


def part1():
    print("Part 1: exact pair collision probabilities, times m")
    print(f"{'m':>3} {'a':>4} {'a2':>4} {'no eta: m*P':>12} {'eta: m*P':>9}")
    worst_no_eta = F(0)
    for m in (3, 4, 5, 7):
        pairs = [(1, 0), (5, 0), (1, 3), (2, 6), (1, 2), (3, 5), (-2, 7), (4, 9), (6, 1)]
        for a, b in pairs:
            p0 = prob_no_eta(a, b, m) * m
            p1 = prob_with_eta(a, b, m) * m
            worst_no_eta = max(worst_no_eta, p0)
            print(f"{m:>3} {a:>4} {b:>4} {str(p0):>12} {str(p1):>9}")
            assert p1 == F(1, 4), (a, b, m, p1)
    # exhaustive small range with eta
    cnt = 0
    for m in (2, 3, 5):
        for a in range(-4, 5):
            for b in range(-4, 5):
                if a != b:
                    assert prob_with_eta(a, b, m) == F(1, 4 * m)
                    cnt += 1
    print(f"with eta: P = 1/(4m) exactly for all {cnt} pairs a != a' in [-4,4], m in 2,3,5")
    # membership probability
    for m in (3, 5):
        for a in range(-3, 4):
            pts = breakpoints([a], m)
            # P(a in B) over (theta, eta): for each theta the eta-measure is 1/2
            for th in pts[:5]:
                xs = a * m * th
                # eta-measure of frac(xs+eta)<1/2 is exactly 1/2
                ps = sorted({F(0), F(1), frac(-xs), frac(HALF - xs)})
                meas = sum(r - l for l, r in zip(ps, ps[1:]) if frac(xs + (l + r) / 2) < HALF)
                assert meas == HALF
    print("with eta: P(a in B) = 1/2 exactly for every a (checked a in [-3,3])")
    print(f"without eta the worst pair seen has m*P = {worst_no_eta}\n")


def part2(trials=3000, seed=1):
    rng = random.Random(seed)
    for _ in range(trials):
        m = rng.randint(2, 30)
        th = F(rng.randint(0, 10**6), 10**6)
        eta = F(rng.randint(0, 10**6), 10**6)
        a, b, c = (rng.randint(-50, 50) for _ in range(3))
        d = a + b - c
        xs = [k * m * th + eta for k in (a, b, c, d)]
        if all(frac(x) < HALF for x in xs):
            fa, fb, fc, fd = (floor(x) for x in xs)
            assert fa + fb == fc + fd  # Freiman 2-hom, even before mod m
    print(f"Part 2: Freiman property floor(x_a)+floor(x_b)=floor(x_c)+floor(x_d) on B: {trials} random checks OK\n")


# ---- Singer difference sets ----
def is_prime(q):
    return q > 1 and all(q % p for p in range(2, int(q**0.5) + 1))


def singer(q):
    """Singer set S in Z_m, m = q^2+q+1, |S| = q+1 (q prime)."""
    m = q * q + q + 1
    # find monic cubic x^3 + c2 x^2 + c1 x + c0 whose root generates GF(q^3)*
    def mul(u, v, poly):
        r = [0] * 5
        for i in range(3):
            for j in range(3):
                r[i + j] = (r[i + j] + u[i] * v[j]) % q
        for k in (4, 3):
            c = r[k]
            if c:
                r[k] = 0
                for i in range(3):
                    r[k - 3 + i] = (r[k - 3 + i] - c * poly[i]) % q
        return r[:3]
    order = q**3 - 1
    for c0, c1, c2 in itertools.product(range(q), repeat=3):
        poly = (c0, c1, c2)
        if c0 == 0:
            continue
        x, cur, seen, ok = [0, 1, 0], [1, 0, 0], [], True
        for i in range(order):
            seen.append(tuple(cur))
            cur = mul(cur, x, poly)
            if cur == [1, 0, 0] and i < order - 1:
                ok = False
                break
        if not ok or cur != [1, 0, 0]:
            continue
        S = sorted({i % m for i in range(order) if seen[i][2] == 0})
        return m, S
    raise ValueError


def is_sidon_mod(S, m):
    diffs = [(x - y) % m for x in S for y in S if x != y]
    return len(diffs) == len(set(diffs))


def is_sidon(A):
    sums = [x + y for i, x in enumerate(A) for y in A[i:]]
    return len(sums) == len(set(sums))


def run(A, m, S, rng):
    th = F(rng.randrange(10**9), 10**9)
    eta = F(rng.randrange(10**9), 10**9)
    t = rng.randrange(m)
    Sset = {(s + t) % m for s in S}
    kept = {}
    for a in A:
        x = a * m * th + eta
        if frac(x) < HALF:
            s = floor(x) % m
            if s in Sset and s not in kept:
                kept[s] = a
    K = sorted(kept.values())
    assert is_sidon(K), K
    return len(K)


def part3(seed=2):
    rng = random.Random(seed)
    print("Part 3: full construction (theta, eta, t random); every output is checked Sidon")
    print(f"{'set':>10} {'n':>4} {'q':>3} {'m':>4} {'mean |K|':>9} {'bound':>7} {'bound/sqrt n':>12}")
    for q in (2, 3, 5, 7, 11, 13):
        m, S = singer(q)
        assert len(S) == q + 1 and is_sidon_mod(S, m)
    for n in (40, 120, 300):
        # q with m = q^2+q+1 closest to 3n/4 among primes
        q = min((q for q in range(2, 40) if is_prime(q)), key=lambda q: abs(q * q + q + 1 - 0.75 * n))
        m, S = singer(q)
        for name, A in (("interval", list(range(1, n + 1))),
                        ("squares", [k * k for k in range(1, n + 1)]),
                        ("random", sorted(rng.sample(range(10 * n), n))),
                        ("2-AP", sorted({k for k in range(n // 2)} | {1000 + 3 * k for k in range(n - n // 2)}))):
            trials = 300
            mean = sum(run(A, m, S, rng) for _ in range(trials)) / trials
            bound = (len(S) / m) * (n / 2 - n * (n - 1) / (8 * m))
            print(f"{name:>10} {n:>4} {q:>3} {m:>4} {mean:>9.2f} {bound:>7.2f} {bound / n**0.5:>12.4f}")
    print("(bound = (|S|/m)(n/2 - n(n-1)/(8m)) is the exact expectation lower bound;"
          " asymptotically 2/(3*sqrt 3) = %.5f)" % (2 / 3 ** 1.5))


if __name__ == "__main__":
    part1()
    part2()
    part3()
    print("ALL CHECKS PASSED")
