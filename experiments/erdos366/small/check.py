"""Independent stdlib checks for ErdosSwarm/Erdos366{Check,Small}.lean.

Usage: python3 -I experiments/erdos366/small/check.py ErdosSwarm/Erdos366Check.lean

1. The list `ps` in the module is exactly the primes 5 <= p <= 997, and `P` is the product of
   the primes below 100.
2. `rs` (39 residues mod 216) is re-derived from 2- and 3-adic valuations: n % 216 is out iff
   2 or 3 divides n exactly once, or divides n + 1 once or twice.
3. The kernel block in Erdos366Small.lean is `List.range' 0 4630` and covers every
   q = n / 216 with n <= 10**6.
4. The Lean test `good` (simulated step by step, with its fuel) succeeds on every n = 216 q + r
   with q < 4630, r in rs, n > 0.
5. A sieve to 10**6 + 1 (computation only): every 3-full m <= 10**6 + 1 divides P ** 20; no
   n <= 10**6 has n 2-full and n + 1 3-full, and no two consecutive 3-full numbers. The fixture's
   numbers are recomputed.
"""
import os
import re
import sys


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def lean_isP(p):
    # isP p = 2 <= p && pf p 2 p : trial division from 2 while d*d <= p, fuel p
    if p < 2:
        return False
    d, fuel = 2, p
    while fuel > 0:
        if p < d * d:
            return True
        if p % d == 0:
            return False
        d += 1
        fuel -= 1
    return False


def ex1(p, m):
    if p == 0:  # Lean: m % 0 = m, so this needs m == 0, and then 0 / 0 % 0 = 0 makes it false
        return False
    return m % p == 0 and (m // p) % p != 0 and lean_isP(p)


def ex3(p, m):
    if p == 0:
        return False
    return m % p == 0 and not ((m // p) % p == 0 and (m // p // p) % p == 0) and lean_isP(p)


def ph1(n, ps):
    return any(ex1(p, n) or ex3(p, n + 1) for p in ps)


def ph2(n, s, k):
    for t in range(s, s + k):
        if n % t == 0 and ex1(n // t, n):
            return True
        if (n + 1) % t == 0 and ex3((n + 1) // t, n + 1):
            return True
    return False


def good(n, ps, P20):
    """'f' if the P^20 filter succeeds, 0 for phase 1, the cofactor s for phase 2, None if all fail."""
    if P20 % (n + 1) != 0:
        return "f"
    if ph1(n, ps):
        return 0
    for s in range(1, 2001):
        if ph2(n, s, 1):
            return s
    return None


def val(p, m):
    e = 0
    while m % p == 0:
        m //= p
        e += 1
    return e


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled (no -O)")
    path = sys.argv[1] if len(sys.argv) > 1 else "ErdosSwarm/Erdos366Check.lean"
    src = open(path).read()
    m = re.search(r"def ps : List ℕ :=\s*\[([0-9,\s]*)\]", src)
    assert m, "ps not found"
    ps = [int(x) for x in m.group(1).replace("\n", " ").split(",")]
    assert ps == [p for p in range(5, 1000) if is_prime(p)], "ps"
    m = re.search(r"def P : ℕ := (\d+)", src)
    assert m, "P not found"
    P = int(m.group(1))
    prod = 1
    for p in range(2, 100):
        if is_prime(p):
            prod *= p
    assert P == prod, "P"
    assert re.search(r"!Nat\.beq \(P \^ 20 % \(n \+ 1\)\) 0 \|\| ph1 n ps \|\| ph2 n 1 2000", src), "good"
    print("1. ps = primes 5..997:", len(ps), "entries; P = product of the", 25, "primes below 100")

    m = re.search(r"def rs : List ℕ :=\s*\[([0-9,\s]*)\]", src)
    assert m, "rs not found"
    rs = [int(x) for x in m.group(1).replace("\n", " ").split(",")]

    def out(r):
        # valuations of 2 (resp. 3) below 3 are fixed by r mod 8 (resp. mod 27)
        for p, mod in ((2, 8), (3, 27)):
            a, b = r % mod, (r + 1) % mod
            if a != 0 and val(p, a) == 1:
                return True
            if b != 0 and val(p, b) in (1, 2):
                return True
        return False

    surv = [r for r in range(216) if not out(r)]
    assert rs == surv and len(rs) == 39, (rs, surv)
    print("2. rs = the", len(rs), "residues mod 216 not ruled out by 2 and 3")

    small = open(os.path.join(os.path.dirname(path), "Erdos366Small.lean")).read()
    assert re.search(r"theorem block : \(List\.range' 0 4630\)\.all good216 = true := by decide \+kernel",
                     small), "block"
    assert 10**6 // 216 == 4629 < 4630
    print("3. block covers q < 4630; n <= 10^6 needs q <= 4629")

    P20 = P**20
    stats = {"f": 0, "ph1": 0, "ph2": 0}
    smax = (0, None)
    for q in range(4630):
        for r in rs:
            n = 216 * q + r
            if n == 0:
                continue
            s = good(n, ps, P20)
            assert s is not None, n
            if s == "f":
                stats["f"] += 1
            elif s == 0:
                stats["ph1"] += 1
            else:
                stats["ph2"] += 1
                smax = max(smax, (s, n))
    assert good(35936, ps, P20) == 32 and not ph2(35936, 1, 31) and ph2(35936, 1, 32)
    assert P20 % 12168 == 0 and ph1(12167, ps) and good(1000001, ps, P20) == "f"
    print("4. good holds on all", sum(stats.values()), "tested n:", stats["f"], "by the filter,",
          stats["ph1"], "by phase 1,", stats["ph2"], "by phase 2 (largest s", smax[0], "at n =",
          str(smax[1]) + ")")

    N = 10**6 + 1
    spf = list(range(N + 1))
    i = 2
    while i * i <= N:
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1

    def minexp(n):
        # the least exponent in the factorisation of n >= 2 (k-full iff minexp >= k)
        e_min = 99
        while n > 1:
            p = spf[n]
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            e_min = min(e_min, e)
        return e_min

    me = [99, 99] + [minexp(n) for n in range(2, N + 1)]
    full3 = [n for n in range(2, N + 1) if me[n] >= 3]
    assert all(P20 % n == 0 for n in full3) and len(full3) == 306
    assert 2**20 > N and 101**3 > N
    hits = [n for n in range(1, 10**6 + 1) if me[n] >= 2 and me[n + 1] >= 3]
    assert hits == [], hits
    hits3 = [n for n in range(1, 10**6 + 1) if me[n] >= 3 and me[n + 1] >= 3]
    assert hits3 == [], hits3
    rev = [n for n in range(1, 10**6 + 1) if me[n] >= 3 and me[n + 1] >= 2]
    assert rev[:2] == [8, 12167], rev
    print("5. 3-full 1 < m <= 10^6 + 1:", len(full3), "(all divide P^20); no n <= 10^6 with n 2-full",
          "and n + 1 3-full; no consecutive 3-full pair; n 3-full with n + 1 2-full:", rev)

    assert 35936 == 2**5 * 1123 and is_prime(1123) and 35937 == 3**3 * 11**3
    assert 35936 % 216 == 80 and 80 in rs and me[35937] >= 3 and me[35936] == 1
    assert 12167 == 23**3 and 12168 == 2**3 * 3**2 * 13**2
    assert 1000002 == 2 * 3 * 166667 and is_prime(166667)
    print("6. fixture numbers: 35936 = 2^5*1123, 35937 = 3^3*11^3, 12168 = 2^3*3^2*13^2,",
          "1000002 = 2*3*166667")
    print("ALL PASS")


if __name__ == "__main__":
    main()
