"""Independent stdlib checks for ErdosSwarm/Erdos364{Check,BlocksA,BlocksB,Small}.lean.

Usage: python3 -I experiments/erdos364/small/check.py ErdosSwarm/Erdos364Check.lean

1. The list `ps` in the module is exactly the primes 5 <= p <= 997.
2. The ten kernel blocks are `List.range' (2778 i) 2778`, i = 0..9, and cover every q with
   36 q + 7 <= 10**6.
3. `mod_36`: a residue n mod 36 survives the 2-adic and 3-adic tests (no member of
   n, n+1, n+2 is 2 mod 4, or 3 or 6 mod 9) iff n % 36 is 7, 27 or 35.
4. The Lean test `good` (simulated step by step, with its fuel) succeeds on every triple tested
   by the blocks.
5. A sieve finds no n <= 10**6 with n, n+1, n+2 all powerful (computation only), and the
   fixture's numbers: 675 = 3^3 5^2, 676 = 2^2 13^2, 677 prime.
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


def ex(p, m):
    if p == 0:  # Lean: m % 0 = m, so this is m == 0 && (0 / 0 % 0 != 0) = false
        return False
    return m % p == 0 and (m // p) % p != 0 and lean_isP(p)


def good(n, ps):
    """0 if phase 1 succeeds, the cofactor s if phase 2 does, None if both fail."""
    for p in ps:
        if ex(p, n) or ex(p, n + 1) or ex(p, n + 2):
            return 0
    for s in range(1, 2001):
        for m in (n, n + 1, n + 2):
            if m % s == 0 and ex(m // s, m):
                return s
    return None


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled (no -O)")
    path = sys.argv[1] if len(sys.argv) > 1 else "ErdosSwarm/Erdos364Check.lean"
    src = open(path).read()
    m = re.search(r"def ps : List ℕ :=\s*\[([0-9,\s]*)\]", src)
    assert m, "ps not found"
    ps = [int(x) for x in m.group(1).replace("\n", " ").split(",")]
    assert ps == [p for p in range(5, 1000) if is_prime(p)], "ps"
    assert re.search(r"ph1 n ps \|\| ph2 n 1 2000", src), "good"
    print("1. ps = primes 5..997:", len(ps), "entries")

    d = os.path.dirname(path)
    blocks = {}
    for name in ("Erdos364BlocksA.lean", "Erdos364BlocksB.lean"):
        for b, a, k in re.findall(r"theorem block(\d+) : \(List\.range' (\d+) (\d+)\)\.all good36 = true",
                                  open(os.path.join(d, name)).read()):
            blocks[int(b)] = (int(a), int(k))
    assert sorted(blocks) == list(range(10)), blocks
    assert all(blocks[i] == (2778 * i, 2778) for i in range(10)), blocks
    qmax = (10**6 - 7) // 36
    assert qmax == 27777 and 36 * qmax + 35 > 10**6 and 27777 < 27780
    print("2. blocks cover q < 27780; needed q <= 27777")

    def bad2(m):
        return m % 4 == 2

    def bad3(m):
        return m % 9 in (3, 6)

    surv = [r for r in range(36) if not any(bad2(r + i) or bad3(r + i) for i in range(3))]
    assert surv == [7, 27, 35], surv
    print("3. surviving residues mod 36:", surv)

    ph2, smax = 0, (0, None)
    for q in range(27780):
        for r in (7, 27, 35):
            n = 36 * q + r
            s = good(n, ps)
            assert s is not None, n
            if s:
                ph2 += 1
                smax = max(smax, (s, n))
    assert good(21123, ps) == 4 and smax == (108, 611171), smax
    print("4. good holds on all", 3 * 27780, "tested triples;", ph2, "need phase 2, largest s",
          smax[0], "at n =", smax[1])

    N = 10**6 + 3
    spf = list(range(N + 1))
    i = 2
    while i * i <= N:
        if spf[i] == i:
            for j in range(i * i, N + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1

    def powerful(n):
        if n == 0:
            return True
        while n > 1:
            p = spf[n]
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            if e == 1:
                return False
        return True

    pw = [powerful(n) for n in range(N + 1)]
    trip = [n for n in range(10**6 + 1) if pw[n] and pw[n + 1] and pw[n + 2]]
    assert trip == [], trip
    pairs = sum(1 for n in range(1, 10**6 + 1) if pw[n] and pw[n + 1])
    assert pw[675] and pw[676] and is_prime(677)
    assert 675 == 3**3 * 5**2 and 676 == 2**2 * 13**2 and 675 % 36 == 27
    print("5. no powerful triple n <= 10^6; consecutive powerful pairs 1 <= n <= 10^6:", pairs)
    print("ALL PASS")


if __name__ == "__main__":
    main()
