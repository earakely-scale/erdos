"""Sidon targets for the terminal-graph census (t-a556ec22f7): Singer, Bose–Chowla and random greedy sets.
Every generator's output is checked to be Sidon (distinct pair sums, doubles included) before use."""
import itertools, random


def is_sidon(S):
    seen = set()
    S = sorted(S)
    for i, a in enumerate(S):
        for b in S[i:]:
            if a + b in seen:
                return False
            seen.add(a + b)
    return True


def _polymulmod(u, v, f, p):
    """u, v: coefficient lists (low first) of degree < deg f; f monic, low first."""
    k = len(f) - 1
    r = [0] * (2 * k - 1)
    for i, a in enumerate(u):
        if a:
            for j, b in enumerate(v):
                r[i + j] = (r[i + j] + a * b) % p
    for d in range(2 * k - 2, k - 1, -1):
        c = r[d]
        if c:
            for j in range(k + 1):
                r[d - k + j] = (r[d - k + j] - c * f[j]) % p
    return r[:k]


def _polypow(u, e, f, p):
    k = len(f) - 1
    r = [1] + [0] * (k - 1)
    while e:
        if e & 1:
            r = _polymulmod(r, u, f, p)
        u = _polymulmod(u, u, f, p)
        e >>= 1
    return r


def _prime_factors(n):
    out, d = set(), 2
    while d * d <= n:
        while n % d == 0:
            out.add(d); n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out


def _primitive_poly(p, k):
    """smallest monic degree-k polynomial over GF(p) for which x has order p^k - 1 (irreducible, since the order is
    p^k - 1 only in a field of p^k elements)"""
    order = p ** k - 1
    one = [1] + [0] * (k - 1)
    x = [0, 1] + [0] * (k - 2)
    for tail in itertools.product(range(p), repeat=k):
        f = list(tail) + [1]
        if f[0] == 0:
            continue
        if _polypow(x, order, f, p) != one:
            continue
        if all(_polypow(x, order // r, f, p) != one for r in _prime_factors(order)):
            return f
    raise ValueError("no primitive polynomial")


def singer(p):
    """Singer set of size p + 1 in Z_{p^2+p+1}, p prime: exponents i with x^i in span{1, x}"""
    f = _primitive_poly(p, 3)
    n = p * p + p + 1
    y = [1, 0, 0]
    out = set()
    for i in range(p ** 3 - 1):
        if y[2] == 0:
            out.add(i % n)
        y = _polymulmod(y, [0, 1, 0], f, p)
    S = sorted(out)
    assert len(S) == p + 1
    sums = {(a + b) % n for a, b in itertools.combinations_with_replacement(S, 2)}
    assert len(sums) == (p + 1) * (p + 2) // 2, "Singer set not Sidon mod n"
    return S, n


def bose_chowla(p):
    """Bose–Chowla set of size p in Z_{p^2-1}, p prime: exponents a with theta^a - theta in GF(p)"""
    f = _primitive_poly(p, 2)
    n = p * p - 1
    y = [1, 0]
    out = []
    for a in range(n):
        if y[1] == 1:                    # theta^a = c + theta, so theta^a - theta = c in GF(p)
            out.append(a)
        y = _polymulmod(y, [0, 1], f, p)
    assert len(out) == p
    sums = {(a + b) % n for a, b in itertools.combinations_with_replacement(out, 2)}
    assert len(sums) == p * (p + 1) // 2, "Bose–Chowla set not Sidon mod n"
    return out, n


def greedy_sidon(M, rng):
    """random-order greedy Sidon subset of [1, M]"""
    order = list(range(1, M + 1))
    rng.shuffle(order)
    S, sums = [], set()
    for x in order:
        new = {x + y for y in S} | {2 * x}
        if new & sums or len(new) != len(S) + 1:
            continue
        S.append(x)
        sums |= new
    return sorted(S)


def targets(M, seed=530):
    """named Sidon targets inside [1, M]: the largest Singer and Bose–Chowla sets that fit (shifted by +1) and two
    random greedy sets"""
    out = []
    p = max(q for q in range(2, 200) if all(q % r for r in range(2, q)) and q * q + q + 1 <= M)
    S, n = singer(p)
    out.append((f"singer(p={p}, n={n})", [s + 1 for s in S]))
    p = max(q for q in range(2, 200) if all(q % r for r in range(2, q)) and q * q - 1 <= M)
    S, n = bose_chowla(p)
    out.append((f"bose_chowla(p={p}, n={n})", [s + 1 for s in S]))
    rng = random.Random(seed)
    for k in range(2):
        out.append((f"greedy(seed={seed}, #{k})", greedy_sidon(M, rng)))
    for name, S in out:
        assert is_sidon(S) and min(S) >= 1 and max(S) <= M, name
    return out


if __name__ == "__main__":
    for M in (1000, 2000):
        for name, S in targets(M):
            print(M, name, len(S), S[:8])
