"""Exact block and unit-circle certificates for the base-five Fourier bound."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import comb, gcd


ALPHABET = (0, 1, 3)
DIGIT_SUMS = Counter(a + b for a in ALPHABET for b in ALPHABET)
MATRICES = tuple(
    (DIGIT_SUMS[r], DIGIT_SUMS[r - 1], DIGIT_SUMS[5 + r], DIGIT_SUMS[4 + r])
    for r in range(5)
)
IDENTITY = (1, 0, 0, 1)


def compose(outer, inner):
    a, b, c, d = outer
    e, f, g, h = inner
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def apply(matrix, state):
    a, b, c, d = matrix
    x, y = state
    return (a * x + b * y, c * x + d * y)


def word_matrix(word):
    result = IDENTITY
    for digit in word:
        result = compose(MATRICES[digit], result)
    return result


def word_value(word):
    value = 0
    for digit in reversed(word):
        value = 5 * value + digit
    return value


def digits(n):
    word = []
    while n:
        n, digit = divmod(n, 5)
        word.append(digit)
    return word


def relative_word(cap, m):
    value = 2 * m - 1
    s = value.bit_length() - 1
    word = [3, 1]
    for bit in range(s):
        if (value >> bit) & 1:
            word.append(2)
        word.append(0)
    word.extend((0, 4))
    length = 2 * ((2 * cap - 1).bit_length() - 1) + 4
    return word + [0] * (length - len(word))


def check_relative_words():
    assert MATRICES == (
        (1, 0, 0, 2), (2, 1, 1, 0), (1, 2, 0, 1), (2, 1, 0, 0), (2, 2, 0, 0)
    )
    cases = 0
    for cap in range(1, 65):
        length = 2 * ((2 * cap - 1).bit_length() - 1) + 4
        seen = set()
        for m in range(1, cap + 1):
            word = relative_word(cap, m)
            value = word_value(word)
            assert len(word) == length and all(0 <= r < 5 for r in word)
            assert word_matrix(word) == (16 * m, 8 * m, 0, 0)
            assert value < 5**length and value % 5 == 3 and value not in seen
            seen.add(value)
            cases += 1
        for last in (3, 4):
            neutral = [3, last] + [0] * (length - 2)
            assert word_matrix(neutral) == (4, 2, 0, 0)
            assert word_value(neutral) == 3 + 5 * last
    print(f"relative words: {cases} matrices at common widths, C=1..64; neutral codes 18,23")


@cache
def liouville(n):
    assert n > 0
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            return -liouville(n // divisor)
        divisor += 1
    return 1 if n == 1 else -1


def two_digit_factors():
    factors = []
    for code in range(25):
        high, low = divmod(code, 5)
        matrix = compose(MATRICES[high], MATRICES[low])
        scale = gcd(*matrix)
        primitive = tuple(x // scale for x in matrix)
        factors.append((primitive, scale))
    return factors


def liouville_classes(factors):
    classes = defaultdict(list)
    for code, (primitive, scale) in enumerate(factors):
        classes[primitive].append((code, liouville(scale)))
    return dict(classes)


def squared_modulus(terms):
    """Chebyshev coefficients of |sum sign*z^code|^2 at x=Re(z)."""
    result = Counter()
    for i, s in terms:
        for j, t in terms:
            result[abs(i - j)] += s * t
    return result


def bernstein_on_unit_interval(chebyshev):
    """Coefficients in degree n of sum_j c_j T_j(2u-1), 0 <= u <= 1."""
    degree = max(chebyshev)
    powers = [0] * (degree + 1)
    previous, current = [], [1]
    for j in range(degree + 1):
        for i, value in enumerate(current):
            powers[i] += chebyshev.get(j, 0) * value
        if j == 0:
            following = [-1, 2]
        else:
            following = [0] * (j + 2)
            for i, value in enumerate(current):
                following[i] -= 2 * value
                following[i + 1] += 4 * value
            for i, value in enumerate(previous):
                following[i] -= value
        previous, current = current, following
    return [
        sum(Fraction(powers[i] * comb(j, i), comb(degree, i)) for i in range(j + 1))
        for j in range(degree + 1)
    ]


def bisect_bernstein(coefficients):
    left, right = [coefficients[0]], [coefficients[-1]]
    row = coefficients
    while len(row) > 1:
        row = [(a + b) / 2 for a, b in zip(row, row[1:])]
        left.append(row[0])
        right.append(row[-1])
    return left, right[::-1]


def check_unit_circle(classes):
    assert Counter(map(len, classes.values())) == {1: 16, 4: 1, 5: 1}
    p = classes[(2, 1, 0, 0)]
    q = classes[(1, 1, 0, 0)]
    assert p == [(3, 1), (13, 1), (18, -1), (23, -1)]
    assert q == [(4, -1), (14, -1), (15, -1), (19, 1), (24, 1)]
    assert 16 + abs(sum(s for _, s in p)) + abs(sum(s for _, s in q)) == 17
    polynomial = Counter({0: 2145})
    for weight, terms in ((120, p), (88, q)):
        for j, c in squared_modulus(terms).items():
            polynomial[j] -= weight * c
    nonzero = {j: c for j, c in polynomial.items() if c}
    assert nonzero == {0: 1225, 1: -176, 4: 176, 9: 176, 11: -176, 15: 416, 20: 416}
    panels = [bernstein_on_unit_interval(nonzero)]
    for _ in range(5):
        panels = [half for panel in panels for half in bisect_bernstein(panel)]
    eighth_bounds = []
    for i in range(0, len(panels), 4):
        lower = min(map(min, panels[i:i + 4]))
        eighth_bounds.append(lower.numerator // lower.denominator)
    assert eighth_bounds == [712, 166, 1053, 848, 938, 10, 161, 346]
    print("two-digit matrices: 16 singleton classes; P4 codes +3,+13,-18,-23; "
          "P5 codes -4,-14,-15,+19,+24")
    print(f"unit-circle polynomial: degree 20; {len(panels)} dyadic panels; "
          f"all {21 * len(panels)} Bernstein coefficients >= {min(eighth_bounds)}")
    print("least Bernstein coefficient in each eighth, rounded down:", *eighth_bounds)
    print("Liouville contraction per two digits: <= 45/2 for all twists, <= 17 at twist zero")


def direct_counts(width):
    values = [0]
    for _ in range(width):
        values = [5 * n + d for n in values for d in ALPHABET]
    counts = [0] * (2 * 5**width)
    for a in values:
        for b in values:
            counts[a + b] += 1
    return counts


def digit_carries(width):
    states = [(1, 0)]
    for _ in range(width):
        states = [apply(matrix, state) for matrix in MATRICES for state in states]
    return states


def direct_twists(counts, start, length, period):
    coefficients = [0] * period
    for n in range(start, start + length):
        coefficients[n % period] += liouville(counts[n])
    return tuple(coefficients)


def operator_twists(classes, high, depth, period):
    """Sum the two-digit operator in Z[X]/(X^period - 1), including the high phase."""
    terminal = word_matrix(digits(high))

    @cache
    def visit(k, state):
        if k == depth:
            a, _ = apply(terminal, state)
            return (liouville(a),) + (0,) * (period - 1)
        result = [0] * period
        for primitive, terms in classes.items():
            following = visit(k + 1, apply(primitive, state))
            for code, sign in terms:
                shift = 25**k * code
                for i, value in enumerate(following):
                    result[(shift + i) % period] += sign * value
        return tuple(result)

    low = visit(0, (1, 0))
    offset = high * 25**depth
    return tuple(low[(i - offset) % period] for i in range(period))


def valuation(n, p):
    assert n > 0
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


def factored_group_value(n, factors):
    """Accumulate the C2 x C3 label from the primitive two-digit matrices."""
    state = (1, 0)
    twos, threes = 0, 0
    while n:
        n, code = divmod(n, 25)
        primitive, scale = factors[code]
        state = apply(primitive, state)
        twos += valuation(scale, 2)
        threes += valuation(scale, 3)
    return (twos + valuation(state[0], 2)) % 2, (threes + valuation(state[0], 3)) % 3


def check_counts(factors, classes):
    width = 6
    size = 5**width
    counts = direct_counts(width)
    states = digit_carries(width)
    assert all(a == counts[n] and b == counts[n + size] and a > 0
               for n, (a, b) in enumerate(states))
    print(f"ordinary and overflow counts: {size} targets versus {9**width} ordered pairs")

    cases = 0
    for depth in range(4):
        length = 25**depth
        starts = sorted({0, (size // length - 1) // 2, size // length - 1})
        for high in starts:
            for period in (1, 2, 3, 4, 5, 7, 12, 25):
                direct = direct_twists(counts, high * length, length, period)
                assert operator_twists(classes, high, depth, period) == direct
                assert abs(sum(direct)) <= 17**depth
                if period == 4:
                    re, im = direct[0] - direct[2], direct[1] - direct[3]
                    assert (re * re + im * im) * 4**depth <= 45**(2 * depth)
                cases += 1
    print(f"Liouville twist polynomials: {cases} aligned-block/period cases in Z[X]/(X^d-1)")

    labels = [factored_group_value(n, factors) for n in range(size)]
    windows = ((0, 1), (11, 251), (83, 1024), (2498, 3125), (6247, 8811))
    progressions = 0
    for start, length in windows:
        for modulus in (1, 2, 4, 5, 7, 12, 25, 31):
            # f(n) takes values in C2 x C3. Count each residue and each output.
            direct = Counter()
            for n in range(start, start + length):
                v = counts[n]
                direct[n % modulus, valuation(v, 2) % 2, valuation(v, 3) % 3] += 1
            for residue in range(modulus):
                first = start + (residue - start) % modulus
                by_value = Counter(labels[n] for n in range(first, start + length, modulus))
                for a in range(2):
                    for b in range(3):
                        assert by_value[a, b] == direct[residue, a, b]
                progressions += 1
    print(f"C2 x C3 residue counts: {progressions} progressions in translated intervals")


def main():
    check_relative_words()
    factors = two_digit_factors()
    classes = liouville_classes(factors)
    check_unit_circle(classes)
    check_counts(factors, classes)


if __name__ == "__main__":
    main()
