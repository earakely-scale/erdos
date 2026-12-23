"""Singer and Bose-Chowla images as dense Sidon targets for the eight marks (REACHDENSE3.md).

Part A (exact, small q): exhaustive check of the image counts and of the collinearity criterion.
Part B (exact arithmetic, heuristic model): expected number of images holding k marks, summed over
the admissible q at both k=3 rows, next to the same count for affine Ruzsa images (REACHDENSE2).
Run: python3 -IB reachdense3.py   (in this directory; a few minutes)
"""
import random
import sys
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt

import numpy as np

sys.path.insert(0, ".")
import reachmob  # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def factor(n):
    f, q = [], 2
    while q * q <= n:
        if n % q == 0:
            f.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        f.append(n)
    return f


def phi(n):
    r = n
    for p in factor(n):
        r = r // p * (p - 1)
    return r


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n) + 1))


# ---------- F_{q^d} for small q, elements as coefficient tuples ----------
def polymulmod(a, b, f, q):
    d = len(f) - 1  # f monic, f[i] coeff of x^i
    r = [0] * (2 * d - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % q
    for k in range(2 * d - 2, d - 1, -1):
        c = r[k]
        if c:
            for i in range(d + 1):
                r[k - d + i] = (r[k - d + i] - c * f[i]) % q
    return tuple(r[:d])


def primitive_field(q, d):
    """Return (f, pw) with x primitive in F_q[x]/f, pw[e] = x^e for 0 <= e < q^d - 1."""
    order = q**d - 1
    for coeffs in np.ndindex(*([q] * d)):
        f = list(coeffs) + [1]
        if f[0] == 0:
            continue
        pw, x = [], tuple([1] + [0] * (d - 1))
        g = tuple([0, 1] + [0] * (d - 2))
        seen = set()
        ok = True
        for e in range(order):
            if x in seen:
                ok = False
                break
            seen.add(x)
            pw.append(x)
            x = polymulmod(x, g, f, q)
        if ok and x == pw[0]:
            return f, pw
    raise AssertionError


def is_sidon_mod(S, N):
    diffs = [(a - b) % N for a in S for b in S if a != b]
    return len(diffs) == len(set(diffs))


def is_sidon_Z(S):
    S = sorted(S)
    sums = [a + b for i, a in enumerate(S) for b in S[i:]]
    return len(sums) == len(set(sums))


def det3(u, v, w, q):
    return (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0])
            + u[2] * (v[0] * w[1] - v[1] * w[0])) % q


def max_collinear_proj(pts, q):
    best = min(2, len(pts))
    for i, j in combinations(range(len(pts)), 2):
        best = max(best, 2 + sum(det3(pts[i], pts[j], pts[k], q) == 0 for k in range(len(pts)) if k not in (i, j)))
    return best


def max_affine_line_off0(pts, q):
    """Max number of points of F_q^2 (nonzero) on one affine line not through 0."""
    best = 1
    n = len(pts)
    for i, j in combinations(range(n), 2):
        a, b = pts[i], pts[j]
        if (a[0] * b[1] - a[1] * b[0]) % q == 0:
            continue  # line through a, b passes through 0 (a, b proportional)
        cnt = 2
        for k in range(n):
            if k in (i, j):
                continue
            c = pts[k]
            if ((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])) % q == 0:
                cnt += 1
        best = max(best, cnt)
    return best


def part_a():
    rng = random.Random(530)
    for q in (3, 5, 7):
        # Singer: N = q^2+q+1, S0 = {x mod N : coeff of t^2 in theta^x is 0}
        f, pw = primitive_field(q, 3)
        N = q * q + q + 1
        S0 = sorted({e % N for e in range(q**3 - 1) if pw[e][2] == 0})
        assert len(S0) == q + 1 and is_sidon_mod(S0, N)
        units = [c for c in range(1, N) if gcd(c, N) == 1]
        images = {frozenset((c * s + v) % N for s in S0) for c in units for v in range(N)}
        assert len(images) == N * phi(N) // 3, (q, len(images))
        lifted_ok = all(is_sidon_Z([r if r else N for r in im]) for im in images)
        assert lifted_ok
        trials = 0
        for _ in range(40):
            Y = rng.sample(range(N), min(8, N - 1))
            brute = max(len(im & set(Y)) for im in images)
            crit = max(max_collinear_proj([pw[(c * y) % (q**3 - 1)] for y in Y], q) for c in units)
            assert brute == crit, (q, Y, brute, crit)
            trials += 1
        print(flush=True); print(f"A Singer q={q} N={N}: |S0|={q+1} perfect difference set; distinct images {len(images)} = N*phi(N)/3; "
              f"all identity lifts Sidon in Z; max marks = max collinear (z^y) over generators z: {trials} random Y OK")
        # Bose-Chowla: N = q^2-1, B = {a : theta^a - theta in F_q}
        f, pw = primitive_field(q, 2)
        N = q * q - 1
        B = sorted(a for a in range(N) if pw[a][1] == 1)  # theta^a = t + c: coefficient of t is 1
        assert len(B) == q and is_sidon_mod(B, N)
        units = [c for c in range(1, N) if gcd(c, N) == 1]
        images = {frozenset((c * s + v) % N for s in B) for c in units for v in range(N)}
        assert len(images) == N * phi(N) // 2, (q, len(images))
        assert all(is_sidon_Z([r if r else N for r in im]) for im in images)
        for _ in range(40):
            Y = rng.sample(range(N), min(8, N - 1))
            brute = max(len(im & set(Y)) for im in images)
            crit = max(max_affine_line_off0([pw[(c * y) % N] for y in Y], q) for c in units)
            assert brute == crit, (q, Y, brute, crit)
        print(f"A Bose q={q} N={N}: |B|={q} Sidon mod N; distinct images {len(images)} = N*phi(N)/2; "
              f"all identity lifts Sidon in Z; max marks = max on an affine line off 0 (z^y): 40 random Y OK")


def expected(images, size, N, k, nmarks=8):
    return float(Fraction(images * comb(nmarks, k) * comb(size, k), comb(N, k)))


def phis_of(Ns, plimit):
    """phi(N) for each N in Ns (all N <= plimit^2), by vectorised trial division."""
    sieve = np.ones(plimit + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, isqrt(plimit) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    P = np.nonzero(sieve)[0].astype(np.int64)
    out = []
    for N in Ns:
        ps = P[(N % P) == 0]
        r, rest = N, N
        for p in ps.tolist():
            r = r // p * (p - 1)
            while rest % p == 0:
                rest //= p
        if rest > 1:
            r = r // rest * (rest - 1)
        out.append(r)
    return out


def part_b():
    for active in (True, False):
        _, I, X, _, ell, _ = reachmob.make_row(3, active)
        m, M = ell**4, ell**8
        need = -(-4 * m // 5)
        name = "active" if active else "published"
        marks = sorted(I)
        assert len(marks) == 8 and len(set(marks)) == 8
        # Singer: prime q with q^2+q+1 <= M, q+1 >= need + |X| (room to delete any lift that lands in X)
        spf = np.zeros(m + 2, dtype=np.int64)  # smallest prime factor sieve up to m+1
        for i in range(2, m + 2):
            if spf[i] == 0:
                spf[i::i][spf[i::i] == 0] = i
        isp = lambda q: spf[q] == q  # noqa: E731

        def phi_s(n):
            r = n
            while n > 1:
                p = int(spf[n])
                r = r // p * (p - 1)
                while n % p == 0:
                    n //= p
            return r
        qs_s = [q for q in range(need + len(X) - 1, m) if q * q + q + 1 <= M and isp(q)]
        Ns = [q * q + q + 1 for q in qs_s]
        assert all(N > max(marks) for N in Ns)  # marks are their own residues, pairwise distinct
        ph = phis_of(Ns, m)
        ES = {k: float(sum(expected(N * f // 3, q + 1, N, k) for q, N, f in zip(qs_s, Ns, ph))) for k in (3, 4, 5, 6)}
        # Bose: prime q with q^2-1 <= M, q >= need + |X|
        qs_b = [q for q in range(need + len(X), m + 1) if q * q - 1 <= M and isp(q)]
        EB = {k: float(sum(expected((q * q - 1) * 2 * phi_s(q - 1) * phi_s(q + 1) // 2, q, q * q - 1, k)
                           for q in qs_b)) for k in (3, 4, 5, 6)}
        assert all(phi_s(q - 1) * phi_s(q + 1) * 2 == phi(q * q - 1) for q in qs_b[:20])
        assert all(isp(q) == is_prime(q) for q in range(need, need + 2000))
        # Ruzsa (REACHDENSE2 stage 1): images (h, lam, d): phi(p-1) * (p-1) * p, size p-1, N = p(p-1)
        top = []
        p = m
        while len(top) < 3:
            if is_prime(p):
                top.append(p)
            p -= 1
        ER = [float(expected(phi(p - 1) * (p - 1) * p, p - 1, p * (p - 1), 3)) for p in top]
        ER4 = [float(expected(phi(p - 1) * (p - 1) * p, p - 1, p * (p - 1), 4)) for p in top]
        print(f"B {name} row: m={m} M={M} ceil(4m/5)={need} |X|={len(X)}")
        print(f"  Ruzsa, three largest p {top}: expected images with a given-size mark set, k=3: "
              f"{[round(e, 1) for e in ER]} (REACHDENSE2 observed roots with >=3 marks: see reachdense2.log); "
              f"k=4: {[f'{e:.2e}' for e in ER4]}")
        print(f"  Singer: {len(qs_s)} primes q in [{qs_s[0]}, {qs_s[-1]}]; expected images holding k marks, "
              f"summed over q: " + ", ".join(f"k={k}: {ES[k]:.4g}" for k in ES)
              + f"; per q at k=4: {ES[4] / len(qs_s):.3g}")
        print(f"  Bose:   {len(qs_b)} primes q in [{qs_b[0]}, {qs_b[-1]}]; expected images holding k marks, "
              f"summed over q: " + ", ".join(f"k={k}: {EB[k]:.4g}" for k in EB)
              + f"; per q at k=4: {EB[4] / len(qs_b):.3g}")
        big = [(q, N, f) for q, N, f in zip(qs_s, Ns, ph) if 100 * q >= 99 * m]
        E4big = float(sum(expected(N * f // 3, q + 1, N, 4) for q, N, f in big))
        print(f"  Singer with q >= 0.99m ({len(big)} primes, room for one deletion repair at the measured ~0.19m cost): "
              f"expected 4-mark images summed over q: {E4big:.4g}")
        print(f"  exhaustive search cost per q: Singer ~ (q+1)^2 = {(qs_s[-1] + 1)**2:.3g} ordered pairs (s,s'), "
              f"Bose ~ q^2 = {qs_b[-1]**2:.3g}")


if __name__ == "__main__":
    part_a()
    part_b()
    print("ALL CHECKS PASSED")
