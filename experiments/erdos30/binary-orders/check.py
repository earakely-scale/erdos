"""Exact checks for binary-orders/NOTES.md. Python 3.9+, standard library."""
from fractions import Fraction


if not __debug__:
    raise SystemExit("assertions required")


def factors(n):
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result.append(n)
    return result


def thresholds(b):
    # The smallest possible primes in P, excluding those dividing b.
    primes = [p for p in range(3, 104) if (p == 3 or p % 3 == 1)
              and p != b and factors(p) == [p]]
    assert len(primes) >= 12
    B = b
    M = b
    for k in range(13):
        if k:
            p = primes[k-1]
            B *= Fraction(2*p, p-1)
            M *= p
        if k <= 11:
            assert B**2 < 2**30
        else:
            assert B**4 < M and p >= 31
            assert Fraction(2*p, p-1)**4 < p
    print(f"b={b} small and large k OK, twelfth prime {p}")


def union_bound():
    exceptions = []
    for n in range(3, 30):
        q = 2**n
        m = q*q + q + 1
        b = 7 if n % 3 == 1 else 1
        P = [p for p in factors(m) if p != b]
        main = Fraction(q+1, b)*(1-sum(Fraction(1, p) for p in P))
        cost = len(P) + (b != 1)
        if main <= 0 or main**2 <= q * cost**2:
            exceptions.append(n)
    assert exceptions == [4, 7, 10]
    print("union bound exceptions", exceptions)


def identities():
    # Compare the polynomials after multiplying distances by the
    # denominator. All have degree <= 2 in t, so three inputs suffice.
    for t in range(3):
        q = 2*t
        m = q*q + q + 1
        f = 2*(q-2)
        rows = [(8*q, 2, 4*q*q, q-1, -2, 0),
                (2*q, q*q, 8*q*q, t, 0, 4),
                (4, 2*q, 8*q*q, 1, 0, 4)]
        for i, (a, b, c, h, j, k) in enumerate(rows):
            assert b-a-h*f == j*m and c-a-(2*q+i)*f == k*m
        q = 7*t + 2
        m = q*q + q + 1
        f = 1-2*q
        L = 7*t*t+5*t+1
        assert 7*L == m
        # f*L = -3*L modulo m. Use the reduced coefficient.
        rows = [(4*q*q, -3*L, 2*q, 12*t+4, -1, 0),
                (4*q*q, 2*q, 1, 2*q, 0, 0),
                (2*q*q, q, 4, q, 0, 2),
                (1, 16*q, 8, 2*q-5, 4, 4),
                (2*q, 1, 8, 1, 0, 4)]
        for i, (a, b, c, h, j, k) in enumerate(rows):
            assert b-a-h*f == j*m and c-a-(2*q+i)*f == k*m
    print("three and five gap tables OK")


def witness(n, polynomial, shift):
    # The recurrence is just a compact encoding of the marks.
    q = 2**n
    m = q*q + q + 1

    def mul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            if a >= q**3:
                a ^= polynomial
            b >>= 1
        return r

    def power(a, e):
        r = 1
        while e:
            if e & 1:
                r = mul(r, a)
            a = mul(a, a)
            e >>= 1
        return r

    Y = power(2, q-1)
    Z = power(Y, q+1)
    marks = []
    y = z = 1
    for i in range(m):
        if 1 ^ y ^ z == 0:
            marks.append((i-shift) % m + 1)
        y, z = mul(y, Y), mul(z, Z)
    assert len(marks) == q+1 and 1 <= min(marks) <= max(marks) <= q*q-q-3
    seen = bytearray(m)
    for a in marks:
        for b in marks:
            if a < b:
                assert seen[b-a] == 0
                seen[b-a] = 1
    assert sum(seen) == q*(q+1)//2
    print(f"n={n} marks={len(marks)} last={max(marks)} differences={sum(seen)}")


if __name__ == "__main__":
    thresholds(1)
    thresholds(7)
    union_bound()
    identities()
    witness(4, 0x1053, 39)
    witness(7, 0x200005, 11599)
    witness(10, 0x40000053, 1419)
    print("OK")
