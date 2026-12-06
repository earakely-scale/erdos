"""Exact difference statistics and Freiman symbol counts over a prime field."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb

from hosts import prior


def additive_stats(points):
    """Positive gap histogram and sumset size by two carry-free convolutions."""
    n, span = len(points), points[-1] - points[0]
    width = (n.bit_length() + 7) // 8
    forward, reverse = (bytearray((span + 1)*width) for _ in range(2))
    for value in points:
        i = value - points[0]
        forward[i*width] = reverse[(span-i)*width] = 1
    polynomial = int.from_bytes(forward, "little")
    product = polynomial * int.from_bytes(reverse, "little")
    digits = product.to_bytes((2*span + 1)*width, "little")
    hist = Counter(int.from_bytes(digits[j:j+width], "little")
                   for j in range((span + 1)*width, len(digits), width))
    hist.pop(0, None)
    assert sum(r*d for r, d in hist.items()) == comb(n, 2)
    square = (polynomial**2).to_bytes((2*span + 1)*width, "little")
    sums = Counter(int.from_bytes(square[j:j+width], "little")
                   for j in range(0, len(square), width))
    sums.pop(0, None)
    assert sum(r*r*d for r, d in sums.items()) == n*n + 2*sum(r*r*d for r, d in hist.items())
    if n <= 50:
        assert hist == Counter(prior["gap_counts"](points).values())
    return hist, sum(sums.values())


def symbol_count(points, p):
    """Reduce the symbol e_i for each point modulo every true additive relation."""
    n = len(points)
    first_pair, basis = {}, {}
    for i, j in combinations_with_replacement(range(n), 2):
        value = points[i] + points[j]
        if value not in first_pair:
            first_pair[value] = i, j
            continue
        a, b = first_pair[value]
        row = [0] * n
        for idx, sign in [(i, 1), (j, 1), (a, -1), (b, -1)]:
            row[idx] += sign
        for col in range(n):
            v = row[col] % p
            if not v:
                continue
            if col not in basis:
                inv = pow(v, -1, p)
                basis[col] = [x*inv % p for x in row]
                break
            row = [(x-v*y) % p for x, y in zip(row, basis[col])]

    dimension = n - len(basis)
    symbols = {}
    free = 0
    for col in reversed(range(n)):
        if col not in basis:
            symbols[col] = tuple(int(j == free) for j in range(dimension))
            free += 1
        else:
            rest = [(v, symbols[j]) for j, v in enumerate(basis[col]) if j > col and v]
            symbols[col] = tuple(-sum(v*w[j] for v, w in rest) % p
                                 for j in range(dimension))
    return len(set(symbols.values())), dimension


def best_restriction(points, p):
    """Exact max_B d_p(B): a transversal of the distinct symbols is injective."""
    for size in range(len(points), 0, -1):
        for subset in combinations(points, size):
            if symbol_count(subset, p)[0] == size:
                return subset
    return ()


def chart_count(host, p):
    if host.chart:
        return len({(x % p, y % p) for x, y in host.chart.values()})
    return len({x % p for x in host.points})
