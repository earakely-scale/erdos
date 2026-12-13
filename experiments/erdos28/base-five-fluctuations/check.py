"""Certify the reset-cycle variance for the base-five digits {0, 1, 3}."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import ceil, floor
from pathlib import Path
from runpy import run_path


# The accepted exponent checker supplies the carry maps and integer log bounds.
exponent = run_path(str(Path(__file__).resolve().parents[1] / "base-five-exponent" / "check.py"))
step = exponent["step"]
log_bounds = exponent["log_bounds"]
SCALE = exponent["SCALE"]
RESET_PROBABILITY = Fraction(2, 5)
DEPTH = 14


@lru_cache(maxsize=None)
def log_integer(n):
    """Integer endpoints for SCALE * log(n), using n = 2^e * x, 1 <= x < 2."""
    assert n > 0
    e = n.bit_length() - 1
    lo, hi = log_bounds(Fraction(n, 2**e))
    ln2_lo, ln2_hi = log_bounds(Fraction(2))
    return e * ln2_lo + lo, e * ln2_hi + hi


def cycle_histograms(depth):
    """Count completed words by (length, multiplier) and unfinished words by total."""
    completed = [Counter() for _ in range(depth + 1)]
    unfinished = Counter()

    def visit(length, state):
        if length == depth:
            unfinished[sum(state)] += 1
            return
        for digit in (3, 4):
            multiplier, overflow = step(state, digit)
            assert overflow == 0
            completed[length + 1][multiplier] += 1
        for digit in (0, 1, 2):
            visit(length + 1, step(state, digit))

    visit(0, (1, 0))
    mass = Fraction(unfinished.total(), 5**depth)
    assert unfinished.total() == 3**depth
    for length in range(1, depth + 1):
        count = completed[length].total()
        assert count == 2 * 3**(length - 1)
        mass += Fraction(count, 5**length)
    assert mass == 1
    return completed, unfinished


def check_ordered_pairs(depth):
    """Build finite digit sets and enumerate ordered sums independently of every carry map."""
    blocks = []
    members = [0]
    completed = [Counter() for _ in range(depth + 1)]
    unfinished = Counter()
    targets = pairs = 0
    for width in range(depth + 1):
        counts = Counter(x + y for x in members for y in members)
        blocks.append(counts)
        pairs += len(members)**2
        for digits in product(range(5), repeat=width):
            n = sum(r * 5**i for i, r in enumerate(digits))
            scalar = 1
            chunk = length = 0
            for digit in digits:
                chunk += digit * 5**length
                length += 1
                if digit in (3, 4):
                    assert blocks[length][chunk + 5**length] == 0
                    scalar *= blocks[length][chunk]
                    chunk = length = 0
            assert scalar * blocks[length][chunk] == counts[n]
            assert scalar * blocks[length][chunk + 5**length] == counts[n + 5**width]
            if digits and digits[-1] >= 3 and all(d < 3 for d in digits[:-1]):
                completed[width][counts[n]] += 1
            if width == depth and all(d < 3 for d in digits):
                unfinished[counts[n] + counts[n + 5**width]] += 1
            targets += 1
        if width < depth:
            members = [x + d * 5**width for d in (0, 1, 3) for x in members]
    assert (completed, unfinished) == cycle_histograms(depth)
    # The two length-two cycles (0,3) and (1,3) have distinct rewards.
    assert (blocks[2][15], blocks[2][16]) == (2, 5)
    return targets, pairs


def sum_logs(histogram):
    lower = upper = 0
    for value, count in histogram.items():
        lo, hi = log_integer(value)
        lower += count * lo
        upper += count * hi
    return lower, upper


def mean_bounds(completed, unfinished):
    """Enclose mu using first-cycle rewards, then intersect with the exponent certificate."""
    depth = len(completed) - 1
    lower = upper = Fraction(0)
    for length in range(1, depth + 1):
        lo, hi = sum_logs(completed[length])
        lower += Fraction(lo, 5**length)
        upper += Fraction(hi, 5**length)
    lo, hi = sum_logs(unfinished)
    lower += Fraction(lo, 5**depth)
    upper += Fraction(hi, 5**depth)
    tail_mass = Fraction(3, 5)**depth
    gain_lo = Fraction(log_integer(12)[0], 5)
    gain_hi = Fraction(log_integer(18)[1], 5)
    cycle_lo = floor(RESET_PROBABILITY * lower + tail_mass * gain_lo)
    cycle_hi = ceil(RESET_PROBABILITY * upper + tail_mass * gain_hi)

    tau_lo, tau_hi = exponent["certificate"](10)
    ln5_lo, ln5_hi = log_integer(5)
    mu_lo = max(cycle_lo, floor(tau_lo * ln5_lo))
    mu_hi = min(cycle_hi, ceil(tau_hi * ln5_hi))
    assert 0 < mu_lo <= mu_hi
    # For every step |delta| <= 3/5 and |E(delta | state)| <= 3/50.
    assert max(mu_hi, log_integer(3)[1] - mu_lo) <= Fraction(3, 5) * SCALE
    assert max(mu_hi - gain_lo, gain_hi - mu_lo) <= Fraction(3, 50) * SCALE
    return (cycle_lo, cycle_hi), (mu_lo, mu_hi)


def squared_bounds(histogram, length, mu, unfinished=False):
    """Bound the sum of squared centered rewards in units of SCALE squared."""
    lower = upper = 0
    cross_coefficient = ceil(Fraction(3, 10) * SCALE)
    remaining_square = ceil(Fraction(117, 100) * SCALE**2)
    for value, count in histogram.items():
        lo, hi = log_integer(value)
        lo -= length * mu[1]
        hi -= length * mu[0]
        small = max(lo, -hi, 0)
        large = max(abs(lo), abs(hi))
        low_sq, high_sq = small**2, large**2
        if unfinished:
            # Remaining centered reward B has |EB| <= 3/20 and E(B^2) <= 117/100.
            cross = cross_coefficient * large
            low_sq = max(0, low_sq - cross)
            high_sq += cross + remaining_square
        lower += count * low_sq
        upper += count * high_sq
    return lower, upper


def variance_bounds(completed, unfinished, mu):
    depth = len(completed) - 1
    lower = upper = Fraction(0)
    for length in range(1, depth + 1):
        lo, hi = squared_bounds(completed[length], length, mu)
        lower += Fraction(lo, 5**length)
        upper += Fraction(hi, 5**length)
    lo, hi = squared_bounds(unfinished, depth, mu, unfinished=True)
    lower += Fraction(lo, 5**depth)
    upper += Fraction(hi, 5**depth)
    return RESET_PROBABILITY * lower / SCALE**2, RESET_PROBABILITY * upper / SCALE**2


def main():
    targets, pairs = check_ordered_pairs(5)
    print(f"Widths 0 through 5 cover {targets} targets and {pairs} ordered pairs.")
    print("Both carry coordinates factor. The complete and unfinished word histograms match direct sums.")
    print("The length-two words (0,3) and (1,3) give reset factors 2 and 5.")
    completed, unfinished = cycle_histograms(DEPTH)
    n_complete = sum(histogram.total() for histogram in completed)
    print(f"Depth {DEPTH} has {n_complete} completed words and {unfinished.total()} unfinished words.")
    print(f"The unfinished probability is {Fraction(3, 5)**DEPTH}. All word probabilities sum to 1.")
    cycle_mu, mu = mean_bounds(completed, unfinished)
    print(f"First-cycle rewards put the mean per digit in [{cycle_mu[0]}/{SCALE}, {cycle_mu[1]}/{SCALE}].")
    print(f"The exponent certificate refines it to [{mu[0]}/{SCALE}, {mu[1]}/{SCALE}].")
    lower, upper = variance_bounds(completed, unfinished, mu)
    denominator = 10**6
    left, right = floor(denominator * lower), ceil(denominator * upper)
    assert 0 < Fraction(left, denominator) < lower <= upper < Fraction(right, denominator)
    assert Fraction(right - left, denominator) < Fraction(1, 1000)
    print(f"{left}/{denominator} < variance per base-five digit < {right}/{denominator}.")
    print(f"Enclosure width {right - left}/{denominator}.")


if __name__ == "__main__":
    main()
