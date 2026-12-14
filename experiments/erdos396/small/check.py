"""Recheck ErdosSwarm/Erdos396Small.lean with exact integers (standard library only).

Usage: python3 -I experiments/erdos396/small/check.py ErdosSwarm/Erdos396Small.lean

1. The module has `case_j : descFactorial n (j + 1) ∣ centralBinom n` for j = 0..11, and
   `erdos_396_le_11` uses the same witnesses.
2. Each witness holds: Legendre's formula gives v_p(C(2n, n)) ≥ v_p(n (n - 1) ⋯ (n - j)) for
   every prime p (trial-division factorisation). For n ≤ 10^5 it is also checked with math.comb.
3. The Kummer data in each case: the listed prime powers multiply to descFactorial n (j + 1),
   the bases are distinct primes, 2n < 2^B, and the number of carries when adding n to itself
   in base p, over digits 1..B-1 (counted as in the Lean filter), is at least the exponent.
4. Computation only: for j ≤ 4 the witness is the least such n.
"""
import math
import re
import sys

K = 11


def desc_fact(n, m):
    out = 1
    for i in range(m):
        out *= n - i
    return out


def vp_fact(n, p):
    s = 0
    while n:
        n //= p
        s += n
    return s


def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def is_prime(p):
    return p >= 2 and factor(p) == {p: 1}


def ok_legendre(n, k):
    if n <= k:
        return False  # descFactorial n (k + 1) = 0, and 0 ∣ x only for x = 0
    need = {}
    for i in range(k + 1):
        for p, e in factor(n - i).items():
            need[p] = need.get(p, 0) + e
    return all(vp_fact(2 * n, p) - 2 * vp_fact(n, p) >= e for p, e in need.items())


def carries(p, n, B):
    # the Lean filter: #{i ∈ Ico 1 B | p ^ i ≤ n % p ^ i + n % p ^ i}
    return sum(1 for i in range(1, B) if p ** i <= 2 * (n % p ** i))


def main():
    src = open(sys.argv[1], encoding="utf-8").read()
    heads = re.findall(r"theorem case_(\d+) : descFactorial (\d+) (\d+) ∣ centralBinom (\d+)", src)
    assert sorted(int(j) for j, *_ in heads) == list(range(K + 1)), heads
    wit = {}
    for j, n1, m, n2 in heads:
        j, n1, m, n2 = int(j), int(n1), int(m), int(n2)
        assert n1 == n2 and m == j + 1, (j, n1, m, n2)
        assert ok_legendre(n1, j), (j, n1)
        if n1 <= 10 ** 5:
            assert math.comb(2 * n1, n1) % desc_fact(n1, m) == 0, (j, n1)
        wit[j] = n1
        print(f"k = {j}: descFactorial {n1} {m} divides centralBinom {n1} (Legendre)")
    used = [int(x) for x in re.findall(r"exact ⟨(\d+), case_\d+⟩", src)]
    assert used == [wit[j] for j in range(K + 1)], used
    assert f"theorem erdos_396_le_{K} : ∀ k : ℕ, k ≤ {K} →" in src
    # Kummer data
    blocks = re.split(r"\ntheorem ", src)
    nkummer = 0
    for blk in blocks:
        m = re.match(r"case_(\d+) : descFactorial (\d+) (\d+)", blk)
        if not m:
            continue
        j, n = int(m.group(1)), int(m.group(2))
        if j <= 1:
            assert "decide +kernel" in blk and "hD" not in blk, j
            continue
        lst = re.search(r"=\s*\[([^\]]*)\]\.prod", blk).group(1)
        pe = [tuple(int(x) for x in t.split("^")) for t in lst.split(",")]
        B = int(re.search(r"\(B := (\d+)\)", blk).group(1))
        prod = 1
        for p, e in pe:
            prod *= p ** e
        assert prod == desc_fact(n, j + 1), j
        ps = [p for p, _ in pe]
        assert len(set(ps)) == len(ps) and all(is_prime(p) for p in ps), j
        assert 2 * n < 2 ** B, j
        for p, e in pe:
            c = carries(p, n, B)
            assert c >= e, (j, p, e, c)
            assert c == vp_fact(2 * n, p) - 2 * vp_fact(n, p), (j, p)  # Kummer = Legendre
        nkummer += len(pe)
        print(f"k = {j}: {len(pe)} prime powers, B = {B}, carries ≥ exponents")
    for j in range(5):
        least = next(n for n in range(1, wit[j] + 1) if ok_legendre(n, j))
        assert least == wit[j], (j, least, wit[j])
        print(f"k = {j}: {wit[j]} is the least witness (computation only)")
    print(f"{nkummer} prime-power certificates checked")
    print("ALL PASS")


if __name__ == "__main__":
    main()
