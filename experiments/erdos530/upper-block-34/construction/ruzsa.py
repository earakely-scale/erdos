"""Exact counts of difference records in the six cyclic Ruzsa slices. Standard library."""

from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "four-column"))
from profile_certificate import DELETION, TYPES

WEIGHTS = tuple(1 - prod(DELETION[b] for b in p) for p in TYPES)
TRIPLES = ((1, 2, 4), (0, 3, 5))  # 15 with 2,6 and 04 with 3,7.


def primitive_root(p):
    assert p > 3 and all(p % d for d in range(2, isqrt(p) + 1))
    n = p - 1
    divisors = []
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            divisors.append(d)
            while n % d == 0:
                n //= d
    if n > 1:
        divisors.append(n)
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // d, p) != 1 for d in divisors))


def slices(p, model):
    assert p % 6 == 1
    k, g = (p - 1) // 6, primitive_root(p)
    h = pow(g, 6, p)
    if model == "raw":
        inv = pow(6, -1, p)
        a = [pow(g, i, p) * inv % p for i in range(6)]
        b = [-i * inv % p for i in range(6)]
    else:
        assert model == "centered"
        a = [pow(g, i, p) for i in (1, 4, 0, 5, 2, 3)]
        b = [0] * 6
    columns = []
    for slope, offset in zip(a, b):
        row = []
        for u in range(k):
            v = (slope * pow(h, u, p) + offset) % p
            row.append(v + p * ((u - v) % k))  # p = 1 mod k
        columns.append(row)
    return columns


def shift_zero(p, columns):
    k = (p - 1) // 6
    width = k * p
    seen = bytearray(width)
    for row in columns:
        for x, y in permutations(row, 2):
            d = (x - y) % width
            assert not seen[d]
            seen[d] = 1
    assert all(bool(used) == (d % k != 0 and d % p != 0) for d, used in enumerate(seen))
    return width - 1 - sum(seen)


def collisions(width, pair, lower, upper):
    """One oriented record per modular gap. Check the physical difference before counting."""
    first = {(a - b) % width: (a - b, b) for a in lower for b in pair}
    assert len(first) == len(lower) * len(pair)
    common = actual = 0
    for a in upper:
        for b in pair:
            signed = a - b
            record = first.get(signed % width)
            if record is None:
                continue
            common += 1
            if record[0] == signed and record[1] != b:
                actual += 1
    return common, actual


def field_collisions(p, columns, triple):
    """Reconstruct the two difference records over F_p, using no table of column gaps."""
    k = (p - 1) // 6
    width = k * p
    shared, lower, upper = [columns[i] for i in triple]
    common = actual = 0
    for r in range(k):
        # The low CRT coordinate is fixed. The second coordinate determines a partner.
        high = {(upper[(v + r) % k] - shared[v]) % p: v for v in range(k)}
        assert len(high) == k
        for u in range(k):
            y = lower[(u + r) % k]
            z = (y - shared[u]) % p
            if z in high:
                v = high[z]
                other = upper[(v + r) % k] - shared[v]
                assert (y - shared[u] - other) % width == 0
                common += 1
                if u != v and y - shared[u] == other:
                    actual += 1
    return common, actual


def four_block_example(p):
    """Choose the most evenly distributed translate, then build its six physical types."""
    assert p % 4 == 1
    g, n = primitive_root(p), p - 1
    period = p * n
    width = period // 4
    powers = [pow(g, j, p) for j in range(n)]
    template = [v + p * ((j - v) % n) for j, v in enumerate(powers)]
    best = None
    for shift in range(period):
        counts = [0] * 4
        for site in template:
            counts[((site + shift) % period) // width] += 1
        score = sum((4 * m - n)**2 for m in counts)
        if best is None or score < best[0]:
            best = (score, shift)
    score, shift = best
    assert score <= 20 * n
    columns = [[] for _ in TYPES]
    for t in sorted((site + shift) % period for site in template):
        block, x = divmod(t, width)
        kind = (0, 1, 4, 5)[block]
        if block >= 2 and not columns[block]:
            kind = block  # One lower singleton of each type 2 and 3.
        columns[kind].append(x)
    residues = []
    for kind, xs in enumerate(columns):
        assert xs
        for x in xs:
            labels = {(x + b * width) % period for b in TYPES[kind]}
            assert len(labels) == 1
            residues.extend(labels)
    assert sorted(residues) == sorted((site + shift) % period for site in template)
    sums = {(x + y) % period for x, y in combinations_with_replacement(residues, 2)}
    assert len(sums) == n * (n + 1) // 2
    return width, [len(row) for row in columns]


def main():
    total = sum(WEIGHTS)
    loss = sum(min(WEIGHTS[x] / 2, WEIGHTS[y], WEIGHTS[z]) for x, y, z in TRIPLES) / 9
    cap = total - loss
    assert total == Fraction(18461, 5000) and cap == Fraction(325987, 90000)
    assert cap**2 / 6 < Fraction(9, 4) < total**2 / 6
    weights = sorted(WEIGHTS, reverse=True)
    other_cap_sq = Fraction(16111, 5000)**2 / 5
    assert max(sum(weights[:s])**2 / s for s in range(1, 6)) == other_cap_sq
    assert max(other_cap_sq, total**2 / 7) < cap**2 / 6
    print(f"raw weight/k = {total}; forced loss/k >= {loss} asymptotically; cap/k = {cap}")
    print("p k L model missing-gaps common/actual(15,2,6) common/actual(04,3,7) squared-cap/L")
    for p in [7, 13, 109, 307, 601, 1201, 3001]:
        k = (p - 1) // 6
        width = k * p
        for model in ["raw", "centered"]:
            columns = slices(p, model)
            missing = shift_zero(p, columns)
            assert missing == 7 * k - 1
            counts = []
            bound = k * total
            for x, y, z in TRIPLES:
                result = collisions(width, columns[x], columns[y], columns[z])
                assert result == field_collisions(p, columns, (x, y, z))
                counts.append("/".join(str(v) for v in result))
                bound -= min(WEIGHTS[x] / 2, WEIGHTS[y], WEIGHTS[z]) * result[1] / k
            print(p, k, width, model, missing, *counts, bound**2 / width)
            if p >= 109:
                assert (k * total)**2 > Fraction(9, 4) * width
                assert bound**2 < Fraction(9, 4) * width
    assert sum(WEIGHTS[i] for i in (0, 1, 4, 5)) / 2 == Fraction(12611, 10000)
    for p in [13, 37, 61, 109]:
        width, counts = four_block_example(p)
        print("four blocks: p, L, six counts =", p, width, counts)


if __name__ == "__main__":
    main()
