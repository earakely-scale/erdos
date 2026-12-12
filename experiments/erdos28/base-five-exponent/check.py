"""Certify the base-five representation exponent using integer and rational arithmetic."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import ceil, floor, prod


DIGITS = (0, 1, 3)
RADIX = 5
NONRESET = (0, 1, 2)
# Each row gives the coefficients of (A', B') in terms of (A, B).
TRANSITIONS = ((1, 0, 0, 2), (2, 1, 1, 0), (1, 2, 0, 1),
               (2, 1, 0, 0), (2, 2, 0, 0))
SCALE = 10**12
TERMS = 12


def step(state, digit):
    a, b = state
    p, q, r, s = TRANSITIONS[digit]
    return p * a + q * b, r * a + s * b


def product_ratio(state):
    """The product of the five total-count multipliers, divided by 12."""
    a, b = state
    t = (a + b)**2
    return Fraction((2 * t + a * b) * (3 * t + 4 * a * b), 6 * t**2)


def check_short_blocks(max_length):
    words = [0]
    states = [(1, 0)]
    suffixes = [(1, 0)]
    suffix_histograms = []
    num_targets = num_pairs = 0
    for k in range(max_length + 1):
        radix_power = RADIX**k
        sums = Counter(x + y for x, y in product(words, repeat=2))
        direct = [(sums[n], sums[radix_power + n]) for n in range(radix_power)]
        assert states == direct
        assert sum(a + b for a, b in direct) == len(words)**2
        for a, b in direct:
            total = a + b
            next_totals = tuple(sum(step((a, b), r)) for r in range(RADIX))
            assert next_totals == (2 * total - a, total + 2 * a, 3 * total - 2 * a,
                                   total + a, 2 * total)
            assert prod(next_totals) == 12 * product_ratio((a, b)) * total**RADIX

        # Count all possible prefixes preceding the most recent reset.
        suffix_histograms.append(Counter(Fraction(a, a + b) for a, b in suffixes))
        predicted = suffix_histograms[k].copy()
        for j in range(k):
            multiplicity = 2 * RADIX**(k - j - 1)
            for theta, count in suffix_histograms[j].items():
                predicted[theta] += multiplicity * count
        assert predicted == Counter(Fraction(a, a + b) for a, b in direct)
        num_targets += radix_power
        num_pairs += len(words)**2
        if k < max_length:
            words = [d * radix_power + x for d in DIGITS for x in words]
            states = [step(v, r) for r in range(RADIX) for v in states]
            suffixes = [step(v, r) for v in suffixes for r in NONRESET]
    return num_targets, num_pairs


@lru_cache(maxsize=None)
def log_bounds(x):
    """Integer endpoints for SCALE * log(x), with 1 <= x <= 2."""
    assert 1 <= x <= 2
    if x == 1:
        return 0, 0
    z = (x - 1) / (x + 1)
    p, q = z.numerator, z.denominator
    power_num, power_den = p, q
    lower = 0
    for j in range(TERMS):
        lower += (2 * SCALE * power_num) // ((2 * j + 1) * power_den)
        power_num *= p * p
        power_den *= q * q
    # Each floor loses less than one unit. The whole remaining series does too.
    assert 9 * SCALE < 4 * (2 * TERMS + 1) * 3**(2 * TERMS + 1)
    return lower, lower + TERMS + 1


def tail_ratios(left, right):
    """Extrema of the product ratio after this suffix for any earlier carry."""
    x, y = product_ratio(left), product_ratio(right)
    crosses_half = (left[0] - left[1]) * (right[0] - right[1]) <= 0
    return min(x, y), Fraction(3, 2) if crosses_half else max(x, y)


def certificate(depth):
    # The two columns are the images of pure no-carry and pure carry inputs.
    columns = [((1, 0), (0, 1))]
    lower = upper = mass = Fraction(0)
    for j in range(depth):
        weight = Fraction(2, RADIX**(j + 1))
        sum_lo = sum_hi = 0
        for left, _ in columns:
            lo, hi = log_bounds(product_ratio(left))
            sum_lo += lo
            sum_hi += hi
        lower += weight * sum_lo
        upper += weight * sum_hi
        mass += weight * len(columns)
        columns = [(step(left, r), step(right, r))
                   for left, right in columns for r in NONRESET]

    # When the last depth digits contain no reset, their earlier state is unknown.
    assert len(columns) == 3**depth
    assert mass + Fraction(len(columns), RADIX**depth) == 1
    tail_lo = tail_hi = 0
    for left, right in columns:
        x, y = tail_ratios(left, right)
        tail_lo += log_bounds(x)[0]
        tail_hi += log_bounds(y)[1]
    lower += Fraction(tail_lo, RADIX**depth)
    upper += Fraction(tail_hi, RADIX**depth)

    ln2 = log_bounds(Fraction(2))
    ln_five_fourths = log_bounds(Fraction(5, 4))
    ln_three_halves = log_bounds(Fraction(3, 2))
    ln5_lo = 2 * ln2[0] + ln_five_fourths[0]
    ln5_hi = 2 * ln2[1] + ln_five_fourths[1]
    ln12_lo = 3 * ln2[0] + ln_three_halves[0]
    ln12_hi = 3 * ln2[1] + ln_three_halves[1]
    return (ln12_lo + lower) / (5 * ln5_hi), (ln12_hi + upper) / (5 * ln5_lo)


def main():
    targets, pairs = check_short_blocks(5)
    print(f"Direct ordered sums, lengths 0 through 5: {targets} targets, {pairs} pairs.")
    print("All carry pairs, five multipliers and last-reset histograms agree.")
    depth = 10
    lo, hi = certificate(depth)
    denominator = 10**8
    left, right = floor(lo * denominator), ceil(hi * denominator)
    assert Fraction(left, denominator) < lo <= hi < Fraction(right, denominator)
    assert (left, right) == (32296038, 32297033)
    assert 0 < Fraction(right - left, denominator) < Fraction(1, 100000)
    print(f"Depth {depth}: {(3**depth - 1)//2} terms before the tail, {3**depth} tail words.")
    print(f"Logarithm scale {SCALE}, {TERMS} terms, integer arithmetic.")
    print(f"{left}/{denominator} < digitLogExponent(5, {{0,1,3}}) < {right}/{denominator}")
    print(f"Certified width {right-left}/{denominator} < 1/100000.")


if __name__ == "__main__":
    main()
