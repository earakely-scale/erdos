"""An explicit threshold for Theorem E (NOTES.md, section 3a) and the complete list of k it leaves undecided.

Standard library only, exact integer arithmetic throughout.  From the repository root:
    python3 -IB experiments/erdos530/upper-block-34/three-type/tiling_threshold.py

Notation.  tau = number of divisors.  Z(N, k) is the bound of Lemma Z for the number of nontrivial zeros of a^
(as in sidon_zeros.py).  "k is excluded" means that inequality (6) of Theorem E fails in the balanced case,
    3 k^2 (k-1)^2 > Z(3k^2, k) * gamma^2 * (6k-2)^2,   gamma^2 = (3 + sqrt 5)/2,
so that no (A, X, Y) with |A| = |X| = |Y| = k, (i) and (T) exists in Z_{3k^2}.

Part 1.  The constant of the Corollary: 2 * 99^2 * 48 >= gamma^2 * 598^2 (so that, for k >= 100,
         48 tau(9k^4) <= k implies that k is excluded).
Part 2.  The finite set S = {k >= 1 : 48 tau(9k^4) > k}, by a depth-first search over factorizations whose
         pruning rule is proved complete in the note; cross-checked against a direct sieve for k <= 400000.
         Also the constant of the bound by hand, tau(9k^4) <= 239 sqrt(k).
Part 3.  The undecided set U = {k >= 2 : k not excluded}.  By the Corollary U is contained in [2, 99] united
         with S, so U is computed exactly by evaluating the criterion on those k.  Cross-checks: the fast
         formula for Z against the definition for k <= 300; the criterion for every k <= 3000 (no use of S).
         The list U is written to undecided_k.txt beside this script when the argument "write" is given;
         otherwise the stored file is compared with the computed list.
Optional:  tiling_threshold.py direct L   evaluates the criterion at every 2 <= k <= L without using S and
         compares with the stored list (L = 400000 covers all of U; 20 s).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
C = 48


# ---------------------------------------------------------------- part 1
def part1():
    # (k-1)/(6k-2) is increasing, so for k >= 100 it is >= 99/598.  The claim
    #   2 * 99^2 * C >= gamma^2 * 598^2,  gamma^2 = (3 + sqrt 5)/2,
    # is  4 * 99^2 * C - 3 * 598^2 >= sqrt(5) * 598^2.
    t = 4 * 99 ** 2 * C - 3 * 598 ** 2
    ok = t > 0 and t * t >= 5 * 598 ** 4
    # and it fails for C = 47 (so 48 is the least integer constant from this estimate at k >= 100)
    t47 = 4 * 99 ** 2 * 47 - 3 * 598 ** 2
    fails47 = not (t47 > 0 and t47 * t47 >= 5 * 598 ** 4)
    print(f"part 1: 2*99^2*{C} >= gamma^2*598^2: {ok}; the same with 47 in place of {C} fails: {fails47}")
    return 0 if ok else 1


# ---------------------------------------------------------------- part 2
def small_primes(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def exceptional_set():
    """All k with C * tau(9 k^4) > k, as a dict k -> factorization (dict prime -> exponent).

    tau(9k^4) = (4 e_3 + 3) * prod_{p != 3} (4 e_p + 1).  For p >= 7 and e >= 1 the local factor
    (4e+1)/p^e of tau(9k^4)/k is at most 5/p < 1 and decreases in e and in p, so deleting the largest
    prime power p^e, p >= 7, from a member of S gives a member of S.  Hence every member is reached from
    its {2,3,5}-part by adjoining prime powers p^e, p >= 7, in increasing order of p through members of S,
    and the search may stop at a prime p as soon as e = 1 fails (it then fails for all larger primes)."""
    # tau(9k^4)/k <= 15/2, so a prime p >= 7 can be adjoined only if C * (15/2) * 5 > p.
    P = [p for p in small_primes(C * 40) if p >= 7]
    S = {}

    def dfs(k, tau, idx, fac):
        S[k] = dict(fac)
        for i in range(idx, len(P)):
            p = P[i]
            if C * tau * 5 <= k * p:
                break
            e, q = 1, p
            while C * tau * (4 * e + 1) > k * q:
                fac[p] = e
                dfs(k * q, tau * (4 * e + 1), i + 1, fac)
                e += 1
                q *= p
            fac.pop(p, None)
        else:
            raise AssertionError("prime list exhausted")   # cannot happen: see the comment on P

    # {2,3,5}-parts m = 2^a 3^b 5^c with C * tau(9 m^4) > m.  Each local factor is below 1 once the
    # exponent exceeds 5, and tends to 0, so exponents up to 40 are far more than enough
    # (the loop asserts that the largest exponents that occur are below 40).
    top = 0
    for a in range(41):
        for b in range(41):
            for c in range(41):
                m = 2 ** a * 3 ** b * 5 ** c
                tau = (4 * a + 1) * (4 * b + 3) * (4 * c + 1)
                if C * tau > m:
                    top = max(top, a, b, c)
                    fac = {p: e for p, e in ((2, a), (3, b), (5, c)) if e}
                    dfs(m, tau, 0, fac)
    assert top < 40
    return S


def hand_bound():
    """The bound by hand of the note: tau(9k^4)^2 <= 239^2 k for every k, so that C tau(9k^4) <= k for
    every k >= (239 C)^2.  sup_k tau(9k^4)^2 / k is the product over the primes of the largest squared
    local factor, (4e+3)^2/3^e at p = 3 and (4e+1)^2/p^e otherwise (e >= 0); for p >= 29 the largest is
    1 (at e = 0), since 25/p < 1 and the factor decreases in e >= 1.  Exact rationals."""
    from fractions import Fraction
    sup = Fraction(1)
    arg = 1
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        loc = [Fraction((4 * e + (3 if p == 3 else 1)) ** 2, p ** e) for e in range(60)]
        assert all(loc[e + 1] < loc[e] for e in range(8, 59))      # decreasing from e = 8 on
        e = max(range(60), key=lambda i: loc[i])
        sup *= loc[e]
        arg *= p ** e
    return sup, arg


def sieve_check(S, L):
    """Direct computation of {k <= L : C * tau(9k^4) > k} with a smallest-prime-factor sieve."""
    spf = list(range(L + 1))
    for i in range(2, int(L ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, L + 1, i):
                if spf[j] == j:
                    spf[j] = i
    direct = []
    for k in range(1, L + 1):
        n, tau, e3 = k, 1, 0
        while n > 1:
            p, e = spf[n], 0
            while n % p == 0:
                n //= p
                e += 1
            if p == 3:
                e3 = e
            else:
                tau *= 4 * e + 1
        tau *= 4 * e3 + 3
        if C * tau > k:
            direct.append(k)
    return direct == sorted(k for k in S if k <= L), len(direct)


# ---------------------------------------------------------------- part 3
def zmax_fast(k, fac):
    """Z(3k^2, k) from the factorization of k.  For n | N, n > 1, with phi Euler's function, psi(n) =
    n prod_{p | n} (1 + 1/p) and w = omega(n):
        sum_{d | n, mu(d) = -1} (n/d) (N d/n - 1) = N 2^(w-1) - (psi(n) - phi(n))/2 ,
    so the class of order n can vanish iff  2 k phi(n) <= N 2^w - psi(n) + phi(n)."""
    N = 3 * k * k
    f = {p: 2 * e for p, e in fac.items()}
    f[3] = f.get(3, 0) + 1
    div = [(1, 1, 1, 1)]                      # (n, phi(n), psi(n), 2^omega(n))
    for p, e in f.items():
        new = []
        for n, ph, ps, w in div:
            new.append((n, ph, ps, w))
            q = 1
            for i in range(1, e + 1):
                q *= p
                new.append((n * q, ph * (q // p) * (p - 1), ps * (q // p) * (p + 1), 2 * w))
        div = new
    z = 0
    for n, ph, ps, w in div:
        if n > 1 and 2 * k * ph <= N * w - ps + ph:
            z += ph
    return z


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


def zmax_slow(k):
    """Z(3k^2, k) straight from the definition (as in sidon_zeros.py)."""
    N = 3 * k * k
    ds = [1]
    for p, e in factor(N).items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]

    def mu(n):
        g = factor(n)
        return 0 if any(e > 1 for e in g.values()) else (-1) ** len(g)

    def phi(n):
        r = n
        for p in factor(n):
            r = r // p * (p - 1)
        return r

    z = 0
    for n in ds:
        if n == 1:
            continue
        neg = sum((n // d) * ((N // n) * d - 1) for d in ds if n % d == 0 and mu(d) == -1)
        if k * phi(n) <= neg:
            z += phi(n)
    return z


def excluded(k, Z):
    """3k^2 (k-1)^2 > Z * ((3 + sqrt 5)/2) * (6k-2)^2, decided in integers."""
    L = 3 * k * k * (k - 1) ** 2
    ZM = Z * (6 * k - 2) ** 2
    t = 2 * L - 3 * ZM
    return t > 0 and t * t > 5 * ZM * ZM


def tau9k4(fac):
    t = 4 * fac.get(3, 0) + 3
    for p, e in fac.items():
        if p != 3:
            t *= 4 * e + 1
    return t


def part3(S, write):
    bad = 0
    # fast formula against the definition
    mism = sum(1 for k in range(2, 301) if zmax_fast(k, factor(k)) != zmax_slow(k))
    print(f"part 3: Z(3k^2, k), fast formula against the definition, 2 <= k <= 300: {mism} mismatches")
    bad += mism
    # the chain Z(3k^2,k) < (3k/2)(tau(9k^4) - 1) and the Corollary, on every k <= 3000 (S not used)
    und3000 = []
    chain = 0
    for k in range(2, 3001):
        fac = factor(k)
        Z = zmax_fast(k, fac)
        if not 2 * Z < 3 * k * (tau9k4(fac) - 1):
            chain += 1
        ex = excluded(k, Z)
        if not ex:
            und3000.append(k)
            if k >= 100 and k not in S:
                chain += 1                    # would contradict the Corollary
    print(f"part 3: 2 <= k <= 3000: not excluded {len(und3000)} values (largest {und3000[-1]}); "
          f"violations of Z < (3k/2)(tau(9k^4)-1) or of the Corollary: {chain}")
    bad += chain
    # the undecided set
    U = [k for k in range(2, 100) if not excluded(k, zmax_fast(k, factor(k)))]
    small = len(U)
    for k in sorted(S):
        if k >= 100 and not excluded(k, zmax_fast(k, S[k])):
            U.append(k)
    if [k for k in U if k <= 3000] != und3000:
        bad += 1
    primes = [k for k in U if len(factor(k)) == 1 and sum(factor(k).values()) == 1]
    print(f"part 3: undecided k (criterion (6) holds with Z(3k^2, k)): {len(U)} values, {small} of them below 100; "
          f"largest {U[-1]}; the ten largest {U[-10:]}")
    print(f"part 3: primes among them: {len(primes)}, largest {primes[-1]}; "
          f"smallest k >= 2 that is excluded: {min(k for k in range(2, 3001) if k not in und3000)}")
    for lo, hi in ((2, 10 ** 2), (10 ** 2, 10 ** 3), (10 ** 3, 10 ** 4), (10 ** 4, 10 ** 5), (10 ** 5, 10 ** 6),
                   (10 ** 6, 10 ** 7), (10 ** 7, 10 ** 8)):
        print(f"    {lo} <= k < {hi}: {sum(1 for k in U if lo <= k < hi)} undecided")
    path = os.path.join(HERE, "undecided_k.txt")
    text = "".join(f"{k}\n" for k in U)
    if write:
        with open(path, "w") as fh:
            fh.write(text)
        print(f"part 3: wrote {len(U)} values to undecided_k.txt")
    else:
        with open(path) as fh:
            same = fh.read() == text
        print(f"part 3: undecided_k.txt equals the computed list: {same}")
        bad += 0 if same else 1
    return bad


def direct(L):
    """Without S: criterion (6) evaluated at every 2 <= k <= L (smallest-prime-factor sieve), compared with
    the stored list restricted to [2, L]."""
    spf = list(range(L + 1))
    for i in range(2, int(L ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, L + 1, i):
                if spf[j] == j:
                    spf[j] = i
    und = []
    for k in range(2, L + 1):
        n, fac = k, {}
        while n > 1:
            p = spf[n]
            fac[p] = fac.get(p, 0) + 1
            n //= p
        if not excluded(k, zmax_fast(k, fac)):
            und.append(k)
    with open(os.path.join(HERE, "undecided_k.txt")) as fh:
        stored = [int(x) for x in fh.read().split()]
    same = und == [k for k in stored if k <= L]
    print(f"direct: criterion (6) at every 2 <= k <= {L}: {len(und)} undecided, largest {und[-1]}; "
          f"equals undecided_k.txt up to {L}: {same}; stored values above {L}: {sum(1 for k in stored if k > L)}")
    return 0 if same else 1


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "direct":
        sys.exit(direct(int(sys.argv[2])))
    sys.setrecursionlimit(10000)
    rc = part1()
    S = exceptional_set()
    ok, cnt = sieve_check(S, 400000)
    print(f"part 2: S = {{k : {C} tau(9k^4) > k}} has {len(S)} elements, largest {max(S)}; "
          f"{sum(1 for k in S if k >= 100)} of them are >= 100; "
          f"agrees with a direct sieve for k <= 400000 ({cnt} elements): {ok}")
    rc += 0 if ok else 1
    sup, arg = hand_bound()
    okh = sup < 239 ** 2 and max(S) < (239 * C) ** 2
    print(f"part 2: sup tau(9k^4)^2 / k = {float(sup):.3f} (at k = {arg}) < 239^2 = {239 ** 2}: {sup < 239 ** 2}; "
          f"so {C} tau(9k^4) <= k for every k >= (239*{C})^2 = {(239 * C) ** 2}, consistent with max S: {okh}")
    rc += 0 if okh else 1
    rc += part3(S, len(sys.argv) > 1 and sys.argv[1] == "write")
    sys.exit(1 if rc else 0)
