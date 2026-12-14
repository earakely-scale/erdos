"""Erdős #1056: k consecutive intervals with products = 1 (mod p).

Intervals [b_0, b_1), ..., [b_{k-1}, b_k) with 2 <= b_0 < ... < b_k <= p have products
(b_{i+1} - 1)! / (b_i - 1)!, so all of them are 1 mod p exactly when q! mod p takes the same
value at the k + 1 points q_i = b_i - 1 in [1, p - 1]. (b_0 >= 2 makes every interval have at
least two elements; an interval containing a multiple of p would have product 0.)

For each k this finds the least prime p with k + 1 such points, by brute force over p, and
asserts the table below. It also re-checks the k = 11 witness that ErdosSwarm/Erdos1056Small.lean
uses (p = 52163) by multiplying out each interval directly.

FC's erdos_1056 also allows b_0 = 1. Any solution reduces mod p to 1 <= b_0 < ... < b_k <= p (the
intervals avoid multiples of p, so they lie in one block (mp, (m+1)p)), and b_0 = 1 is the point
q_0 = 0 with 0! = 1. So the literal FC count adds q = 0 to the class of residue 1. The second
table (EXPECTED_FC) is the least prime under that convention, up to k = 12, and the script checks
the FC k = 12 witness 1, 2, 3925, ..., 52162 at p = 52163 directly.

Usage: python3 -I minprimes.py   (stdlib only, about a minute)
"""
from collections import defaultdict

if not __debug__:
    raise SystemExit("run without -O: the checks are asserts")

LIMIT = 52164

# least prime p (b_0 >= 2) for k = 2..11, with the boundaries b_i = q_i + 1 found for it
EXPECTED = {2: 11, 3: 17, 4: 23, 5: 71, 6: 71, 7: 599, 8: 599, 9: 3011, 10: 27901, 11: 52163}
# least prime p for FC's literal statement (b_0 = 1 allowed), k = 2..12
EXPECTED_FC = {2: 5, 3: 17, 4: 17, 5: 23, 6: 71, 7: 599, 8: 599, 9: 3011, 10: 3011, 11: 52163,
               12: 52163}
WITNESS_P = 52163
WITNESS_B = [2, 3925, 7292, 7428, 18520, 24932, 26082, 27232, 33644, 44736, 44872, 52162]


def primes_below(n):
    s = bytearray([1]) * n
    s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n) if s[i]]


def classes(p):
    """The sets of q in [1, p-1] with equal q! mod p, keyed by the residue."""
    by_res = defaultdict(list)
    f = 1
    for q in range(1, p):
        f = f * q % p
        by_res[f].append(q)
    return by_res


def best_class(p):
    """The largest set of q in [1, p-1] with equal q! mod p (first such residue)."""
    return max(classes(p).values(), key=len)


def best_class_fc(p):
    """The same with q = 0 (b_0 = 1, 0! = 1) added to the class of residue 1."""
    by_res = classes(p)
    by_res[1] = [0] + by_res[1]
    return max(by_res.values(), key=len)


def main():
    found = {}
    found_fc = {}
    for p in primes_below(LIMIT):
        if p < 3:
            continue
        qs = best_class(p)
        for k in range(2, len(qs)):
            found.setdefault(k, (p, [q + 1 for q in qs[:k + 1]]))
        qs = best_class_fc(p)
        for k in range(2, len(qs)):
            found_fc.setdefault(k, (p, [q + 1 for q in qs[:k + 1]]))
    for k in sorted(EXPECTED):
        p, b = found[k]
        print(f"k = {k:2d}: least p = {p:6d}, boundaries {b}")
        assert p == EXPECTED[k], (k, p)
    for k in sorted(EXPECTED_FC):
        p, b = found_fc[k]
        print(f"FC (b_0 = 1 allowed) k = {k:2d}: least p = {p:6d}, boundaries {b}")
        assert p == EXPECTED_FC[k], (k, p)
    # direct check of the Lean witness
    b = WITNESS_B
    assert all(b[i] < b[i + 1] for i in range(len(b) - 1)) and 2 <= b[0] and b[-1] <= WITNESS_P
    for i in range(len(b) - 1):
        prod = 1
        for n in range(b[i], b[i + 1]):
            prod = prod * n % WITNESS_P
        assert prod == 1, (i, prod)
    assert all(WITNESS_P % d for d in range(2, int(WITNESS_P ** 0.5) + 1))
    # FC's literal k = 12: prepend b_0 = 1, the interval {1} has product 1
    b = [1] + WITNESS_B
    assert len(b) == 13 and all(b[i] < b[i + 1] for i in range(12))
    for i in range(12):
        prod = 1
        for n in range(b[i], b[i + 1]):
            prod = prod * n % WITNESS_P
        assert prod == 1, (i, prod)
    print("OK")


if __name__ == "__main__":
    main()
