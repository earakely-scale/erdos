"""Finite certificates for the joint law of shifted base-five counts."""

from collections import Counter
from fractions import Fraction
from functools import cache


def advance(state, digit):
    a, b = state
    if digit == 0:
        return a, 2 * b
    if digit == 1:
        return 2 * a + b, a
    if digit == 2:
        return a + 2 * b, b
    if digit == 3:
        return 2 * a + b, 0
    return 2 * a + 2 * b, 0


def carry_pair(n, width):
    state = (1, 0)
    for _ in range(width):
        n, digit = divmod(n, 5)
        state = advance(state, digit)
    assert n == 0
    return state


def direct_counts(width):
    """Enumerate ordered pairs of summands, with no target carry recursion."""
    basis = [0]
    for j in range(width):
        basis = [x + d * 5**j for d in (0, 1, 3) for x in basis]
    counts = [0] * (2 * 5**width)
    for x in basis:
        for y in basis:
            counts[x + y] += 1
    return counts


def first_modulus(span):
    modulus = 1
    while modulus < span:
        modulus *= 5
    return modulus


def cylinder_levels(span, last_modulus):
    """Yield first stops and live residues at each successive modulus."""
    modulus = first_modulus(span)
    live = list(range(modulus))
    while modulus < last_modulus:
        stopped, continuing = [], []
        for x in live:
            for digit in range(5):
                child = x + modulus * digit
                if x + span < modulus and digit >= 3:
                    stopped.append(child)
                else:
                    continuing.append(child)
        modulus *= 5
        live = continuing
        yield modulus, stopped, live


def literal_stop(n, span, last_modulus):
    """Locate a common reset by comparing high parts of the two endpoints."""
    place = first_modulus(span)
    while place < last_modulus:
        high = n // place
        if high == (n + span) // place and high % 5 in (3, 4):
            return 5 * place
        place *= 5
    return None


def relative_counts(count, x, offsets):
    anchor = count(x)
    return tuple(Fraction(count(x + h), anchor) for h in offsets)


def check_profiles(counts, offsets, depth):
    span, modulus = offsets[-1], 5**depth
    base = first_modulus(span)
    weights = Counter()
    live_count = base

    def count(n):
        return carry_pair(n, depth)[0]

    for j, (place, stopped, live) in enumerate(cylinder_levels(span, modulus), 1):
        assert len(live) == (base + span) * 3**j - span
        assert len(stopped) == 5 * live_count - len(live)
        live_count = len(live)
        for x in stopped:
            weights[relative_counts(count, x, offsets)] += modulus // place

    # At the full width, classify every residue afresh. Its profile is
    # computed directly from ordered pairs, independently of carry_pair.
    direct = Counter()
    for x in range(modulus):
        if literal_stop(x, span, modulus) is not None:
            direct[relative_counts(counts.__getitem__, x, offsets)] += 1
    assert direct == weights
    assert sum(weights.values()) + live_count == modulus
    return weights, live_count


@cache
def liouville(n):
    assert n > 0
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            return -liouville(n // divisor)
        divisor += 1 if divisor == 2 else 2
    return 1 if n == 1 else -1


def lift_stops(stopped, signed):
    """Each previously stopped residue has five extensions of the same sign."""
    live, total = 1, 0
    rows = [(total, live)]
    for count, score in zip(stopped[1:], signed[1:]):
        live = 5 * live - count
        total = 5 * total + score
        rows.append((total, live))
    return rows


def adjacent_rows(depth):
    """Read the low digits of n and n+1 and stop at a shared reset."""
    stopped = [0] * (depth + 1)
    signed = [0] * (depth + 1)

    def visit(level, first, second, carry):
        for digit in range(5):
            new_carry, other_digit = divmod(digit + carry, 5)
            a = advance(first, digit)
            b = advance(second, other_digit)
            if carry == 0 and digit >= 3:
                stopped[level] += 1
                signed[level] += liouville(a[0]) * liouville(b[0])
            elif level < depth:
                visit(level + 1, a, b, new_carry)

    visit(1, (1, 0), (1, 0), 1)
    return lift_stops(stopped, signed)


def shared_high_rows(depth):
    """Build first-reset words from the high end, tracking R(t), R(t-1)."""
    stopped = [0] * (depth + 1)
    signed = [0] * (depth + 1)

    def visit(width, a, b):
        stopped[width] += 1
        signed[width] += liouville(a) * liouville(2 * a + b)
        if width < depth:
            visit(width + 1, a, 2 * b)      # t becomes 5*t
            visit(width + 1, 2 * a + b, a)  # t becomes 5*t+1
            visit(width + 1, a, 2 * a + b)  # t becomes 5*t+2

    visit(1, 2, 1)  # Most significant digit 3
    visit(1, 2, 2)  # Most significant digit 4
    return lift_stops(stopped, signed)


def adjacent_certificate(counts, direct_width):
    adjacent = adjacent_rows(11)
    common_high = shared_high_rows(13)
    for k, (total, live) in enumerate(adjacent):
        assert live == 2 * 3**k - 1
        if k:
            assert total == 2 * common_high[k - 1][0] - adjacent[k - 1][0]
        if k <= direct_width:
            direct = sum(
                liouville(counts[x]) * liouville(counts[x + 1])
                for x in range(5**k)
                if literal_stop(x, 1, 5**k) is not None
            )
            assert direct == total
        if k in (7, 9, 11):
            print(f"adjacent depth {k}: signed {total}, unresolved {live}, modulus {5**k}")
    assert adjacent[11] == (995788, 354293)
    for k, (total, live) in enumerate(common_high):
        assert live == 3**k
        if k < direct_width:
            direct = sum(
                liouville(counts[t]) * liouville(counts[5 * t + 1])
                for t in range(5**k)
                if literal_stop(t, 0, 5**k) is not None
            )
            assert direct == total

    total, live = common_high[-1]
    denominator = 3 * 5**13
    lower = Fraction(total - live, denominator)
    upper = Fraction(total + live, denominator)
    print(f"shared high part depth 13: signed {total}, unresolved {live}, modulus {5**13}")
    print(f"adjacent correlation in [{lower}, {upper}]")
    assert Fraction(1995, 100000) < lower <= upper < Fraction(2084, 100000)


def valuation_class(n):
    assert n > 0
    out = []
    for prime, period in ((2, 2), (3, 3)):
        exponent = 0
        while n % prime == 0:
            n //= prime
            exponent += 1
        out.append(exponent % period)
    return tuple(out)


def shifted_class(residue, shift):
    return (residue[0] + shift[0]) % 2, (residue[1] + shift[1]) % 3


def class_difference(x, y):
    return (x[0] - y[0]) % 2, (x[1] - y[1]) % 3


def check_pair_law(weights, live, counts, depth):
    """Compute (1) for all 36 adjacent valuation-class pairs."""
    modulus = 5**depth
    group = [(i, j) for i in range(2) for j in range(3)]
    by_difference = Counter()
    for (_, ratio), weight in weights.items():
        delta = class_difference(valuation_class(ratio.numerator),
                                 valuation_class(ratio.denominator))
        by_difference[delta] += weight

    # Apply every common shift to the two directly enumerated values.
    direct = Counter()
    for x in range(modulus):
        if literal_stop(x, 1, modulus) is not None:
            a = valuation_class(counts[x])
            b = valuation_class(counts[x + 1])
            for g in group:
                direct[shifted_class(a, g), shifted_class(b, g)] += 1
    for a in group:
        for b in group:
            assert direct[a, b] == by_difference[class_difference(b, a)]

    weight = by_difference[(1, 2)]
    denom = len(group) * modulus
    assert weight == 561 and Fraction(weight + live, denom) < Fraction(1, 36)
    print(f"joint pair ((0,0),(1,2)): probability in "
          f"[{Fraction(weight, denom)}, {Fraction(weight + live, denom)}]")


def check_translates(counts):
    offsets = (0, 1, 7)
    depth, modulus = 4, 5**4
    levels = list(cylinder_levels(offsets[-1], modulus))
    # Endpoints include alignment, partial cylinders and singletons.
    intervals = [(0, 3125), (619, 1), (622, 19), (2701, 4629), (61237, 9999)]
    certified_count = 0
    for start, length in intervals:
        fitted, observed = Counter(), Counter()
        for place, stopped, _ in levels:
            for x in stopped:
                factors = [carry_pair(x + h, depth)[0] for h in offsets]
                low_classes = [valuation_class(v) for v in factors]
                first = (start - x + place - 1) // place
                end = (start + length - x + place - 1) // place
                for t in range(first, end):
                    high = counts[t]
                    n = x + place * t
                    assert all(factor * high == counts[n + h]
                               for factor, h in zip(factors, offsets))
                    shift = valuation_class(high)
                    fitted[tuple(shifted_class(v, shift) for v in low_classes)] += 1
        for n in range(start, start + length):
            if literal_stop(n, offsets[-1], modulus) is not None:
                observed[tuple(valuation_class(counts[n + h]) for h in offsets)] += 1
        assert fitted == observed
        certified_count += sum(observed.values())
    print(f"translated group tuples: {len(intervals)} intervals, {certified_count} stopped positions")


def main():
    width = 7
    counts = direct_counts(width)
    modulus = 5**width
    assert sum(counts) == 3 ** (2 * width)
    for x in range(modulus):
        assert carry_pair(x, width) == (counts[x], counts[modulus + x])
    print(f"ordered pairs: {sum(counts)}, both carry counts agree on {modulus} residues")
    for offsets in ((0,), (0, 0), (0, 1), (0, 1, 1, 4), (0, 5),
                    (0, 3, 7, 11), (0, 2, 25), (0, 5, 26), (0, 31, 125)):
        weights, live = check_profiles(counts, offsets, 6)
        print(f"offsets {offsets}, modulus {5**6}: {len(weights)} rational profiles, {live} unresolved")
        if offsets == (0, 1):
            check_pair_law(weights, live, counts, 6)
    check_translates(counts)
    adjacent_certificate(counts, width)


if __name__ == "__main__":
    main()
