"""Finite certificates for multiplicative values of the base-five representation count."""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import gcd


def carry(word, a, b):
    for digit in word:
        if digit == 0:
            b = 2 * b
        elif digit == 1:
            a, b = 2 * a + b, a
        elif digit == 2:
            a = a + 2 * b
        elif digit == 3:
            a, b = 2 * a + b, 0
        elif digit == 4:
            a, b = 2 * (a + b), 0
        else:
            raise ValueError(digit)
    return a, b


def matrix(word):
    a, c = carry(word, 1, 0)
    b, d = carry(word, 0, 1)
    return a, b, c, d


def encode(word):
    value = 0
    for digit in reversed(word):
        value = 5 * value + digit
    return value


def forcing_word(bound, m):
    """Pad the accepted short word for 2*m to the common width for bound."""
    assert 1 <= m <= bound
    width = 2 * ((2 * bound - 1).bit_length() - 1) + 4
    bits = (2 * m - 1).bit_length() - 1
    remainder = 2 * m - 1 - 2**bits
    word = [3, 1]
    for bit in range(bits):
        if (remainder >> bit) & 1:
            word.append(2)
        word.append(0)
    word.extend([0, 4])
    assert len(word) <= width
    return tuple(word + [0] * (width - len(word)))


def verify_forcing_words():
    for bound in (1, 2, 3, 18, 257):
        words = [forcing_word(bound, m) for m in range(1, bound + 1)]
        width = len(words[0])
        assert len({encode(word) for word in words}) == bound
        for m, word in enumerate(words, 1):
            assert len(word) == width and word[0] == 3
            assert matrix(word) == (16 * m, 8 * m, 0, 0)
        print(f"common words: M={bound} width={width} distinct={len(words)}")
    classes = set(product(range(2), range(3)))
    for a, b in ((1, 0), (0, 1), (2, 1), (7, 4)):
        for high in ((), (1,), (1, 2, 4), (0, 3)):
            residues = set()
            for i, j in classes:
                m = 2**i * 3**j
                state = carry(forcing_word(18, m), a, b)
                value, _ = carry(high, *state)
                assert value == 8 * (2 * a + b) * carry(high, 1, 0)[0] * m
                residues.add((valuation(value, 2) % 2, valuation(value, 3) % 3))
            assert residues == classes
    print("C2 x C3: all 6 classes in each of 16 low/high contexts")


def valuation(n, p):
    assert n > 0
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


def liouville(n):
    assert n > 0
    sign = 1
    p = 2
    while p * p <= n:
        while n % p == 0:
            sign = -sign
            n //= p
        p = 3 if p == 2 else p + 2
    return -sign if n > 1 else sign


def valuation_parities(n):
    return valuation(n, 2) % 2, valuation(n, 3) % 2


def matrix_bundles(width, label, classes):
    """Each bundle consists of (block, scalar) pairs, one in each class."""
    base = 5**width
    sums = ordered_sums(width)
    groups = defaultdict(lambda: defaultdict(list))
    for word in product(range(5), repeat=width):
        block = encode(word)
        entries = matrix(word)
        assert entries == (sums[block], sums[block - 1] if block else 0,
                           sums[base + block], sums[base + block - 1])
        scalar = gcd(*entries)
        primitive = tuple(entry // scalar for entry in entries)
        groups[primitive][label(scalar)].append((block, scalar))

    bundles = []
    for bins in groups.values():
        bundles.extend(zip(*(bins[g] for g in classes)))
    codes = [code for bundle in bundles for code, _ in bundle]
    assert len(set(codes)) == len(codes)
    return bundles


def ordered_sums(width):
    """Enumerate the actual ordered pairs, including sums above the cutoff."""
    limit = 5**width
    elements = [0]
    place = 1
    for _ in range(width):
        elements = [digit * place + x for digit in (0, 1, 3) for x in elements]
        place *= 5
    counts = [0] * (2 * limit)
    for a in elements:
        for b in elements:
            counts[a + b] += 1
    assert len(elements) == 3**width and sum(counts) == 9**width
    return counts


def direct_counts(width):
    limit = 5**width
    counts = ordered_sums(width)
    states = [(1, 0)]
    for _ in range(width):
        states = [carry((digit,), a, b) for digit in range(5) for a, b in states]
    assert all((counts[n], counts[limit + n]) == state for n, state in enumerate(states))
    print(f"direct counts: digits={width} targets={limit} ordered_pairs={sum(counts)}"
          f" max_R={max(counts[:limit])}")
    return counts[:limit]


def check_replacements(counts, target_width, block_width, bundles, label, classes):
    """Use direct counts at every position and with every low and high context."""
    block_base = 5**block_width
    expected = set(classes)
    checks = 0
    for pos in range(target_width - block_width + 1):
        low_base = 5**pos
        for high in range(len(counts) // (low_base * block_base)):
            for low in range(low_base):
                offset = high * low_base * block_base + low
                for bundle in bundles:
                    scaled = [(counts[offset + block * low_base], scalar)
                              for block, scalar in bundle]
                    first, first_scalar = scaled[0]
                    assert all(value * first_scalar == first * scalar for value, scalar in scaled)
                    assert {label(value) for value, _ in scaled} == expected
                    checks += 1
    return checks


def check_aligned(labels, base, good, classes):
    """Separate the avoiding targets in each complete aligned interval."""
    missing = base - len(good)
    period = 1
    k = 0
    while period <= len(labels):
        has_good = [False] * period
        for n in range(period):
            quotient = n
            for _ in range(k):
                if quotient % base in good:
                    has_good[n] = True
                    break
                quotient //= base
        bad_count = missing**k
        assert has_good.count(False) == bad_count
        max_error = 0
        for start in range(0, len(labels) - period + 1, period):
            balanced = Counter()
            total = Counter(labels[start:start + period])
            for offset, hit in enumerate(has_good):
                if hit:
                    balanced[labels[start + offset]] += 1
            assert all(len(classes) * balanced[g] == period - bad_count for g in classes)
            max_error = max(max_error, *(abs(len(classes) * total[g] - period) for g in classes))
        assert max_error <= (len(classes) - 1) * bad_count
        print(f"  k={k} intervals={len(labels) // period} avoiding={bad_count}"
              f" max_scaled_discrepancy={max_error}")
        k += 1
        period *= base


def maximal_blocks(start, stop, base):
    cursor = start
    while cursor < stop:
        size, level = 1, 0
        while cursor % (size * base) == 0 and cursor + size * base <= stop:
            size *= base
            level += 1
        parent = cursor // (size * base) * size * base
        assert parent < start or parent + size * base > stop
        yield cursor, size, level
        cursor += size


def check_translated(signs):
    prefix = [0]
    for sign in signs:
        prefix.append(prefix[-1] + sign)
    limit = len(signs)
    intervals = {(a, b) for b in range(1, 126) for a in range(b)}
    endpoints = {0, 1, limit - 1, limit}
    for size in (5, 25, 125, 625, 3125, 15625):
        for point in (size, 2 * size, limit - size):
            endpoints.update(range(point - 1, point + 2))
    intervals.update((a, b) for a in endpoints for b in endpoints if 0 <= a < b <= limit)
    for start, stop in intervals:
        by_level = Counter()
        budget = 0
        for left, size, level in maximal_blocks(start, stop, 25):
            assert abs(prefix[left + size] - prefix[left]) <= 17**level
            by_level[level] += 1
            budget += 17**level
        assert sum(count * 25**level for level, count in by_level.items()) == stop - start
        assert max(by_level.values()) <= 48
        assert abs(prefix[stop] - prefix[start]) <= budget
    print(f"translated sign sums: intervals={len(intervals)} all integer cover bounds passed")


@cache
def count_from_low_digits(n):
    """Condition directly on the two summands' low digits for a large target."""
    if n == 0:
        return 1
    return sum(count_from_low_digits((n - a - b) // 5)
               for a, b in product((0, 1, 3), repeat=2)
               if a + b <= n and (n - a - b) % 5 == 0)


def check_large_translates():
    assert (count_from_low_digits(5**40 - 1), count_from_low_digits(5**40)) == (2**40, 2)
    for center in (5**40, 314159 * 5**25):
        start, stop = center - 3 * 625 - 7, center + 2 * 625 + 11
        prefix = [0]
        for n in range(start, stop):
            prefix.append(prefix[-1] + liouville(count_from_low_digits(n)))
        budget = 0
        for left, size, level in maximal_blocks(start, stop, 25):
            assert abs(prefix[left + size - start] - prefix[left - start]) <= 17**level
            budget += 17**level
        assert abs(prefix[-1]) <= budget
        print(f"large translate: center={center} length={stop - start}"
              f" sign_sum={prefix[-1]} cover_bound={budget}")


def main():
    verify_forcing_words()
    target_width = 7
    counts = direct_counts(target_width)
    assert (counts[141], counts[216]) == (10, 20)
    signs = [liouville(n) for n in counts]
    parities = [valuation_parities(n) for n in counts]
    for first in (3, 4):
        for before, after in ((0, 3), (2, 4)):
            assert matrix((first, after)) == tuple(2 * x for x in matrix((first, before)))
    print("manual Liouville pairs: 4 disjoint pairs among 25 digit blocks")
    cases = [(2, "Liouville", liouville, (-1, 1), signs, 17),
             (4, "Liouville", liouville, (-1, 1), signs, 191),
             (4, "v2,v3 mod 2", valuation_parities, tuple(product(range(2), repeat=2)),
              parities, 585)]
    for width, name, label, classes, labels, expected_avoiding in cases:
        bundles = matrix_bundles(width, label, classes)
        good = {code for bundle in bundles for code, _ in bundle}
        avoiding = 5**width - len(good)
        assert avoiding == expected_avoiding
        checks = check_replacements(counts, target_width, width, bundles, label, classes)
        print(f"{name}: width={width} bundles={len(bundles)} avoiding_blocks={avoiding}"
              f" direct_context_checks={checks}")
        check_aligned(labels, 5**width, good, classes)
    check_translated(signs)
    check_large_translates()


if __name__ == "__main__":
    main()
