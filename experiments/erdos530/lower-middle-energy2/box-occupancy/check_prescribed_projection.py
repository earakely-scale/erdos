"""Certify the integer Sidon maxima for a fixed digit projection and a common shift."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, count, product
from math import factorial


def sample_size(p):
    # log(2) = 2 sum_{j >= 0} 1 / ((2j+1) 3^(2j+1)).
    # Successive terms have ratio below 1/9.
    lower = Fraction(0)
    term = Fraction(2, 3)
    for k in count(1, 2):
        lower += term
        term *= Fraction(k, 9 * (k + 2))
        upper = lower + 9 * term / 8
        n = (p**2 * lower) // 1
        if p**2 * upper < n + 1:
            return n


def center_interval(n, p):
    rho = Fraction(n, p**2)
    assert 0 < rho < 1
    # Degrees 6 and 7 of the alternating series enclose exp(-rho).
    upper_exp = sum((-rho)**j / factorial(j) for j in range(7))
    lower_exp = upper_exp - rho**7 / factorial(7)
    return 1 - upper_exp, 1 - lower_exp


def exceptional(maximum, p, center):
    value = Fraction(maximum, p)
    lower, upper = center
    tolerance = Fraction(1, 4)
    if value - upper >= tolerance or lower - value >= tolerance:
        return True
    assert value - lower < tolerance and upper - value < tolerance
    return False


def base_value(digits, base):
    return sum(digit * base**i for i, digit in enumerate(digits))


def integer_fibres(s, p, n):
    squares = sorted({u*u % p for u in range(p)})
    cells = list(product(range(p), squares))  # Lexicographic (x,y) order.
    extra = n - len(cells)
    assert 0 < extra < len(cells) and 2 * len(cells) == p * (p + 1)
    blocks = [tuple((u // 8**i) % 8 for i in range(s)) for u in range(p)]
    rows = defaultdict(list)
    for index, (x, y) in enumerate(cells):
        for tag in range(2 if index < extra else 1):
            row = blocks[x] + blocks[y] + (tag,)
            image = (base_value(row[:s], 8) % p, base_value(row[s:2*s], 8) % p)
            assert image == (x, y)
            rows[image].append(row)
    assert set(rows) == set(cells)
    killed = {tuple((a - b) % p for a, b in zip(first, second))
              for fibre in rows.values() for first in fibre for second in fibre
              if first != second}
    assert killed == {(0,)*(2*s) + (t % p,) for t in (-1, 1)}
    fibres = {cell: tuple(base_value(row, 16) for row in fibre)
              for cell, fibre in rows.items()}
    assert sum(map(len, fibres.values())) == n
    assert len({v for fibre in fibres.values() for v in fibre}) == n
    return fibres


def strict_sidon(values):
    sums = {x + y for x, y in combinations_with_replacement(values, 2)}
    return len(sums) == len(values) * (len(values) + 1) // 2


def slice_maximum(fibres):
    assert all(1 <= len(fibre) <= 2 for fibre in fibres)
    representatives = [fibre[0] for fibre in fibres]
    doubles = [fibre for fibre in fibres if len(fibre) == 2]
    assert strict_sidon(representatives)
    # Each proposed extra point has an integer pair-sum certificate.
    for _, extra in doubles:
        assert strict_sidon(representatives + [extra])
    # Any larger set would retain both points in two distinct fibres.
    for (v0, v1), (w0, w1) in combinations(doubles, 2):
        assert v0 + w1 == v1 + w0
    return len(representatives) + bool(doubles)


def exhaustive_maximum(values):
    return max(size for size in range(len(values) + 1)
               for subset in combinations(values, size) if strict_sidon(subset))


def check_sample(s, p, *, exhaustive=False):
    n = sample_size(p)
    r = 2*s + 1
    assert 8**s // 2 < p <= 8**s
    assert 8**r <= (49*r + 1) * n and n <= p**2
    fibres = integer_fibres(s, p, n)
    center = center_interval(n, p)
    assert Fraction(1, 2) - Fraction(1, p**2) < center[0] < center[1] <= Fraction(1, 2)

    histogram = Counter()
    bad = set()
    for a, b in product(range(p), repeat=2):
        curve = [((a + u) % p, (u*u + b) % p) for u in range(p)]
        occupied = [fibres[cell] for cell in curve if cell in fibres]
        hits = len(occupied)
        if b == 0:
            assert hits == p
        else:
            roots = sum((u*u + b) % p == 0 for u in range(p))
            assert 2 * hits == p - 1 + roots
        maximum = slice_maximum(occupied)
        if exhaustive:
            assert maximum == exhaustive_maximum([v for fibre in occupied for v in fibre])
        histogram[hits, maximum] += 1
        if exceptional(maximum, p, center):
            bad.add((a, b))
    assert bad == {(a, 0) for a in range(p)}
    nonconsecutive = (0, 2, 5)
    if exhaustive:
        families = [d for k in range(p + 1) for d in combinations(range(p), k)]
    else:
        families = [(d,) for d in range(p)] + [(), nonconsecutive, tuple(range(p))]
    for offsets in families:
        shifts = {(a, t) for a, t in product(range(p), repeat=2)
                  if any((a, (t + d) % p) in bad for d in offsets)}
        assert shifts == {(a, (-d) % p) for d in offsets for a in range(p)}
        assert len(shifts) == p * len(offsets)
        if offsets == nonconsecutive:
            print(f"p={p}, D={offsets}: {len(shifts)}/{p**2} exceptional shifts")

    print(f"s={s}, p={p}, n={n}, image={len(fibres)}, doubled={n - len(fibres)}")
    print(f"(H,M) across {p**2} translates: {dict(sorted(histogram.items()))}")
    print(f"Checked {len(families)} offset families and both signed tag differences.")
    return n, len(fibres), histogram


if __name__ == "__main__":
    small = check_sample(1, 7, exhaustive=True)
    assert small == (33, 28, {(3, 3): 12, (3, 4): 9, (4, 4): 6, (4, 5): 15, (7, 8): 7})
    large = check_sample(2, 37)
    assert large == (948, 703, {(18, 19): 666, (19, 20): 666, (37, 38): 37})
