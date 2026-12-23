"""Independent verifier for a Bose-Chowla image found by bosescan.c (REACHDENSE5.md).

Usage: python3 -IB verify_bose.py q A B c v [Bfile]
Checks from scratch, in pure Python:
  * q prime, x^2 - A x - B irreducible over F_q, and t (= x) of order N = q^2-1 in F_{q^2}^*;
  * gcd(c, N) = 1, and which of the eight active-row marks y lie in c*Bose + v, using
        y in c*B + v  <=>  t^(c^-1 (y - v) mod N) lies in t + F_q;
  * the image is admissible: q >= ceil(4m/5) + |X|, q^2 - 1 <= M, every mark < N;
  * with Bfile (the set B dumped by bosescan.c): it is exactly {b : t^b in t + F_q}, of size q, and a random
    2000-element sample of it has pairwise distinct differences mod N, none divisible by q+1
    (Bose-Chowla says the whole set is Sidon mod N; that theorem is used, not re-proved).
"""
import random
import sys

sys.path.insert(0, ".")
import reachmob  # noqa: E402


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def main():
    q, A, Bc, c, v = (int(a) for a in sys.argv[1:6])
    _, I, X, _, ell, _ = reachmob.make_row(3, True)
    m, M = ell**4, ell**8
    marks = sorted(I)
    N = q * q - 1
    assert all(q % p for p in range(2, int(q**0.5) + 1)), "q not prime"
    assert pow((A * A + 4 * Bc) % q, (q - 1) // 2, q) == q - 1, "x^2-Ax-B reducible"

    def mul(x, y):
        c0, c1, c2 = x[0] * y[0], x[0] * y[1] + x[1] * y[0], x[1] * y[1]
        return ((c0 + c2 * Bc) % q, (c1 + c2 * A) % q)

    def pw(x, e):
        r = (1, 0)
        while e:
            if e & 1:
                r = mul(r, x)
            x = mul(x, x)
            e >>= 1
        return r
    t = (0, 1)
    fN = factor(N)
    assert all(pw(t, N // p) != (1, 0) for p in fN), "t not primitive"
    assert q >= -(-4 * m // 5) + len(X) and N <= M and max(marks) < N, "q not admissible"
    from math import gcd
    assert gcd(c, N) == 1
    u = pow(c, -1, N)
    inside = [y for y in marks if pw(t, u * (y - v) % N)[1] == 1]
    print(f"q={q} N={N} = {fN}; t^2={A}t+{Bc} primitive; c={c} v={v}")
    print(f"marks in the image c*B+v: {len(inside)} -> {inside}")
    if len(sys.argv) > 6:
        Bset = [int(s) for s in open(sys.argv[6])]
        assert len(Bset) == q and len(set(Bset)) == q and all(0 <= b < N for b in Bset)
        assert all(pw(t, b)[1] == 1 for b in Bset), "an element is not in the Bose set"
        rng = random.Random(530)
        S = rng.sample(Bset, 2000)
        D = [(a - b) % N for a in S for b in S if a != b]
        assert len(D) == len(set(D)) and all(d % (q + 1) for d in D)
        Bs = set(Bset)
        assert inside == [y for y in marks if u * (y - v) % N in Bs]
        print(f"Bfile: exactly the {q} logs of t+F_q; 2000-sample Sidon mod N, no difference = 0 mod q+1; "
              "membership agrees with the file")
    return len(inside)


if __name__ == "__main__":
    main()
