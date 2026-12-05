"""Standard-library cross-check of the cadical result: in Z_N, N = 3k^2, there is no system with
|A| = |X| = |Y| = k satisfying (i)-(iv) modulo N whose 3k^2 shift-2 differences x - a, a - x, y - a are distinct
(the exact tiling (T)).  Tilings (T) alone do exist; the script enumerates all of them with 0 in A
(|A| = |X| = |Y| = k; all conditions are invariant under a common translation), counts separately those whose A is
a Sidon set modulo N (a necessary part of (i)), and on each tiling evaluates the conclusions of Proposition 2
(identity (1), a nontrivial zero of the transform of 1_A, and (2)), which need (T) only.
usage: tiling_bruteforce.py k"""
import cmath, itertools, sys
from fractions import Fraction as Q
k = int(sys.argv[1]); N = 3 * k * k
def dset(S):
    return [(s - t) % N for s in S for t in S if s != t]
def conditions(A, X, Y):          # (i)-(iv) of Lemma 1, read modulo N
    d = dset(A) + dset(X) + dset(Y)
    if len(set(d)) != len(d): return False
    dA = set(dset(A))
    if any((x - y) % N in dA for x in X for y in Y): return False
    off = {(a + b) % N for a in A for b in A if a != b}
    if any((x + z) % N in off for x in X for z in X): return False
    alls = {(a + b) % N for a in A for b in A}
    return not any((x + y) % N in alls for x in X for y in Y)
def check_prop2(A, X, Y):          # Proposition 2 needs (T) only: identity (1), a zero of a^, and (2); floating point
    ft = lambda S, j: sum(cmath.exp(2j * cmath.pi * s * j / N) for s in S)
    W = X + Y
    zsum, zeros = 0.0, 0
    for j in range(1, N):
        a, x, w = ft(A, j), ft(X, j), ft(W, j)
        if abs(w * a.conjugate() + a * x.conjugate()) > 1e-9: return False
        if abs(a) < 1e-9:
            zeros += 1; zsum += (abs(w) ** 2 - abs(x) ** 2) ** 2
    f = [sum((p - q) % N == g for p in W for q in W) - sum((p - q) % N == g for p in X for q in X) for g in range(N)]
    c = Q(len(Y), len(A))
    exact = N * sum((v - c) ** 2 for v in f)
    return zeros > 0 and abs(zsum - exact) < 1e-6 * exact and exact >= N * (len(Y) - c) ** 2 > 0
tilings = sidonA = good = pairs = prop2 = 0
for rest in itertools.combinations(range(1, N), k - 1):
    A = (0,) + rest
    a_sidon = len(set(dset(A))) == k * (k - 1)
    for X in itertools.combinations(range(N), k):
        cov = {(x - a) % N for x in X for a in A} | {(a - x) % N for x in X for a in A}
        if len(cov) != 2 * k * k: continue
        pairs += 1
        cand = [y for y in range(N) if all((y - a) % N not in cov for a in A)]
        for Y in itertools.combinations(cand, k):
            if len({(y - a) % N for y in Y for a in A}) == k * k:
                tilings += 1
                sidonA += a_sidon
                good += conditions(A, X, Y)
                prop2 += check_prop2(A, X, Y)
print("k = %d, N = %d, 0 in A: (A, X) with 2k^2 distinct differences: %d; tilings (T): %d; of these with A Sidon: %d;"
      " of these satisfying (i)-(iv): %d; Proposition 2 confirmed on %d of %d tilings (T)"
      % (k, N, pairs, tilings, sidonA, good, prop2, tilings))
