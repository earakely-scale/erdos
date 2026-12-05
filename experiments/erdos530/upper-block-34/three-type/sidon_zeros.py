"""Spectral zeros of a Sidon set in Z_N (Lemma Z) and the criterion of Theorem E (NOTES.md, section 3a).

Standard library only.  From the repository root:
    python3 -IB experiments/erdos530/upper-block-34/three-type/sidon_zeros.py [seed]

Part 1 (floating point for the Fourier side, tolerance 1e-6): on random maximal Sidon sets A in Z_N,
  for every order n > 1 the sum of |a^(j)|^2 over the characters of order n equals
  sum_{d | n} mu(d) (n/d) (k + m_d); the zeros of a^ fill whole order classes; a class with a zero
  fails the hypothesis of Lemma Z; and the number of zeros is at most zmax(N, k).
Part 2 (exact integers): for which k the balanced inequality of Theorem E,
  3k^2 (k-1)^2 <= zmax(3k^2, k) * gamma^2 * (6k-2)^2,  gamma^2 = (3 + sqrt 5)/2,
  fails (then no system with (i) and (T) exists in Z_{3k^2}).
Part 3 (floating point): the pointwise bounds |x^|^2 + |y^|^2 <= B and | |x^ + y^|^2 - |x^|^2 | <= gamma B,
  B = n0 - 1 + |E|, gamma = (1 + sqrt 5)/2, on random systems with (i) (X and Y need not be disjoint there).
"""
import cmath
import random
import sys
from math import gcd


def factor(n):
    f = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return sorted(ds)


def mu(n):
    f = factor(n)
    return 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)


def phi(n):
    r = n
    for p in factor(n):
        r = r // p * (p - 1)
    return r


def class_can_vanish(N, k, n):
    """True iff the first inequality of Lemma Z FAILS for a Sidon set of size k in Z_N and characters
    of order n, that is  k phi(n) <= sum_{d | n, mu(d) = -1} (n/d) (N d / n - 1)."""
    g = N // n
    neg = sum((n // d) * (g * d - 1) for d in divisors(n) if mu(d) == -1)
    return k * phi(n) <= neg


def zmax(N, k):
    """Z(N, k): the number of j != 0 in Z_N whose order fails the first inequality of Lemma Z."""
    return sum(phi(n) for n in divisors(N) if n > 1 and class_can_vanish(N, k, n))


def excluded(k):
    """Exact test of  3k^2 (k-1)^2 > Z * ((3 + sqrt 5)/2) * (6k-2)^2  with Z = zmax(3k^2, k):
    2L - 3ZM > sqrt(5) ZM, decided in integers."""
    L = 3 * k * k * (k - 1) ** 2
    ZM = zmax(3 * k * k, k) * (6 * k - 2) ** 2
    t = 2 * L - 3 * ZM
    return t > 0 and t * t > 5 * ZM * ZM


GAMMA = (1 + 5 ** 0.5) / 2


def is_sidon_cyc(A, N):
    seen = set()
    for a in A:
        for b in A:
            if a != b:
                d = (a - b) % N
                if d in seen:
                    return False
                seen.add(d)
    return True


def random_sidon(N, rng):
    """A maximal Sidon set of Z_N (repeated summands allowed: all differences a - b, a != b, distinct),
    built greedily along a random order."""
    A = []
    diffs = set()
    for c in rng.sample(range(N), N):
        new = set()
        ok = True
        for a in A:
            for d in ((c - a) % N, (a - c) % N):
                if d in diffs or d in new:
                    ok = False
                new.add(d)
        if ok:
            A.append(c)
            diffs |= new
    return A


def transform_sq(S, j, N):
    return abs(sum(cmath.exp(2j * cmath.pi * j * s / N) for s in S)) ** 2


def check_set(N, A):
    """Returns (number of failed checks, number of zeros of a^ at j != 0)."""
    k = len(A)
    bad = 0
    zeros = 0
    for n in divisors(N):
        if n == 1:
            continue
        g = N // n                               # characters of order n: j with gcd(j, N) = g
        left = 0.0
        nz = 0
        for j in range(g, N, g):
            if gcd(j, N) == g:
                v = transform_sq(A, j, N)
                left += v
                if v < 1e-9:
                    nz += 1
        right = 0
        for d in divisors(n):
            m = mu(d)
            if m == 0:
                continue
            h = g * d                            # K_d = (N/h) Z_N, of order h = N d / n
            mh = sum(1 for a in A for b in A if a != b and (a - b) % (N // h) == 0)
            if mh > h - 1:
                bad += 1
            right += m * (n // d) * (k + mh)
        if abs(left - right) > 1e-6 * max(1, right):
            bad += 1                             # Moebius identity
        if nz:
            zeros += nz
            if nz != phi(n):
                bad += 1                         # conjugates vanish together
            if not class_can_vanish(N, k, n):
                bad += 1                         # Lemma Z
    if zeros > zmax(N, k):
        bad += 1
    return bad, zeros


def part1(seed):
    rng = random.Random(seed)
    tot = bad = withzero = 0
    for N in list(range(6, 61)) + [72, 84, 90, 96, 120]:
        for _ in range(40 if N <= 60 else 15):
            A = random_sidon(N, rng)
            assert is_sidon_cyc(A, N)
            b, z = check_set(N, A)
            tot += 1
            bad += b
            withzero += z > 0
    print(f"part 1: random maximal Sidon sets checked: {tot}; failed checks "
          f"(identity, whole classes, Lemma Z, zero bound): {bad}; sets with at least one zero: {withzero}")
    return bad


def is_prime(n):
    return n > 1 and all(n % p for p in range(2, int(n ** 0.5) + 1))


def part2():
    primes = [k for k in range(2, 6000) if is_prime(k)]
    left = [k for k in primes if not excluded(k)]
    print(f"part 2: primes k < 6000 not excluded: {len(left)}, namely {left}")
    K = 3000
    rest = [k for k in range(2, K + 1) if not excluded(k)]
    print(f"part 2: 2 <= k <= {K} not excluded: {len(rest)} values; largest {rest[-1]}; "
          f"smallest excluded k: {min(k for k in range(2, K + 1) if excluded(k))}")
    for k in (4, 5, 7, 11, 89, 97, 101, 1009, 2000, 2310, 3000):
        N = 3 * k * k
        Z = zmax(N, k)
        ratio = 3 * k * k * (k - 1) ** 2 / (Z * (3 + 5 ** 0.5) / 2 * (6 * k - 2) ** 2)
        print(f"  k={k} N={N} Z={Z} lhs/rhs={ratio:.4f} excluded={excluded(k)}")
    ok = all(zmax(3 * k * k, k) <= 3 * k - 1 for k in primes if k >= 5)
    print(f"part 2: Z(3k^2, k) <= 3k - 1 for every prime 5 <= k < 6000: {ok}")
    return 0 if ok and left and max(left) == 89 else 1


def part3(seed):
    rng = random.Random(seed)
    worst = worst_f = 0.0
    cnt = bad = 0
    for N in (31, 48, 60, 75, 91):
        for _ in range(30):
            sets = [[], [], []]
            diffs = set()
            for c in [rng.randrange(N) for _ in range(6 * N)]:
                S = sets[rng.randrange(3)]
                if c in S:
                    continue
                new = set()
                ok = True
                for a in S:
                    for d in ((c - a) % N, (a - c) % N):
                        if d in diffs or d in new:
                            ok = False
                        new.add(d)
                if ok:
                    S.append(c)
                    diffs |= new
            n0 = sum(len(S) for S in sets)
            E = [e for e in range(1, N) if e not in diffs]
            for j in range(1, N):
                tr = [transform_sq(S, j, N) for S in sets]
                eh = sum(cmath.exp(2j * cmath.pi * j * e / N) for e in E).real
                if abs(sum(tr) - (n0 - 1) + eh) > 1e-6:
                    bad += 1                     # |a^|^2 + |x^|^2 + |y^|^2 = n0 - 1 - E^(chi)
                B = n0 - 1 + len(E)
                r = (tr[1] + tr[2]) / B
                if r > 1 + 1e-9:
                    bad += 1
                worst = max(worst, r)
                xy = [sum(cmath.exp(2j * cmath.pi * j * s / N) for s in S) for S in sets[1:]]
                F = abs(xy[0] + xy[1]) ** 2 - abs(xy[0]) ** 2    # |w^|^2 - |x^|^2, w = 1_X + 1_Y
                if abs(F) > GAMMA * B + 1e-9:
                    bad += 1
                worst_f = max(worst_f, abs(F) / (GAMMA * B))
                cnt += 1
    print(f"part 3: pointwise bounds checked at {cnt} characters on 150 random systems with (i); "
          f"failures: {bad}; max of (|x^|^2+|y^|^2)/B = {worst:.4f}; "
          f"max of | |w^|^2-|x^|^2 | / (gamma B) = {worst_f:.4f}   (B = n0-1+|E|)")
    return bad


if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rc = part1(seed) + part2() + part3(seed + 1)
    sys.exit(1 if rc else 0)
