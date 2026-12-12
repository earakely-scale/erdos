"""Exact checks for the #530 exceptional window. A set bit records a survivor."""

from collections import Counter
from fractions import Fraction
from math import comb, isqrt


Q = Fraction(186757, 216000)
B = Fraction(93, 100)


def choose(n, j):
    return comb(n, j) if 0 <= j <= n else 0


def joint_count(m, s, k, u):
    """Masks with k survivors, u of them in a distinguished s-site set."""
    return choose(s, u) * choose(m - s, k - u)


def check_single_windows():
    pairs = 0
    for m in range(9):
        for template in range(1 << m):
            counts = Counter()
            for mask in range(1 << m):
                counts[mask.bit_count(), (mask & template).bit_count()] += 1
                pairs += 1
            for k in range(m + 2):
                for u in range(m + 2):
                    assert counts[k, u] == joint_count(m, template.bit_count(), k, u)
    assert pairs == 87_381
    print(f"Joint counts agree for {pairs:,} template/mask pairs at lengths 0 through 8.")


def check_trials(m, template, k, threshold, blocks, q):
    """Enumerate a stream and compare aligned misses and overlapping hits."""
    s = template.bit_count()
    count = sum(joint_count(m, s, k, u) for u in range(threshold, s + 1))
    rate = count * q**k * (1 - q)**(m - k)
    length = blocks * m
    denominator = q.denominator**length
    weights = [
        q.numerator**j * (q.denominator - q.numerator)**(length - j)
        for j in range(length + 1)
    ]
    mask_m = (1 << m) - 1
    aligned_misses = 0
    overlapping_hits = 0
    for stream in range(1 << length):
        hits = []
        for start in range(length - m + 1):
            window = (stream >> start) & mask_m
            hits.append(window.bit_count() == k and (window & template).bit_count() >= threshold)
        weight = weights[stream.bit_count()]
        if not any(hits[::m]):
            aligned_misses += weight
        if any(hits):
            overlapping_hits += weight
    miss = Fraction(aligned_misses, denominator)
    hit = Fraction(overlapping_hits, denominator)
    assert miss == (1 - rate)**blocks
    assert 1 - miss <= hit <= max(0, length - m + 1) * rate
    return miss, hit


def check_window_positions():
    for q in (Fraction(0), Fraction(1, 2), Q, Fraction(1)):
        for blocks in range(4):
            check_trials(3, 0b101, 2, 2, blocks, q)
            check_trials(4, 0b1011, 2, 2, blocks, q)
            check_trials(3, 0, 0, 0, blocks, q)
    miss, hit = check_trials(2, 0b01, 1, 1, 2, Fraction(1, 2))
    assert (miss, hit) == (Fraction(9, 16), Fraction(11, 16))
    print(f"Two fair aligned blocks miss the word 10 with probability {miss}.")
    print(f"Among all three starts in four fair bits the hit probability is {hit}.")


def log_bounds(x):
    """Rational bounds from the series for 2 atanh((x-1)/(x+1))."""
    assert x > 0
    z = (x - 1) / (x + 1)
    terms = 4
    partial = 2 * sum(z**(2 * j + 1) / (2 * j + 1) for j in range(terms))
    degree = 2 * terms + 1
    error = 2 * abs(z)**degree / (degree * (1 - z*z))
    return partial - error, partial + error


def divergence_bounds(x):
    first_lo, first_hi = log_bounds(x / Q)
    second_lo, second_hi = log_bounds((1 - x) / (1 - Q))
    return x * first_lo + (1 - x) * second_lo, x * first_hi + (1 - x) * second_hi


def check_constants():
    kappa = Q + Fraction(141, 10**6)
    a_squared = B**2 * Q
    slack = a_squared - kappa**2
    assert slack == Fraction(352382219, 182250000000000)
    assert 2**19 * slack > B**2
    scale = 10**24
    root = isqrt(a_squared.numerator * scale**2 // a_squared.denominator)
    lo, hi = Fraction(root, scale), Fraction(root + 1, scale)
    assert Q < kappa < lo < hi < 1 and lo**2 <= a_squared < hi**2

    # D(x || Q) increases for x > Q, so its endpoint enclosures suffice.
    lower = divergence_bounds(lo)[0]
    upper = divergence_bounds(hi)[1]
    assert Fraction(862988045, 10**16) < lower <= upper < Fraction(862988046, 10**16)
    print(f"Squared threshold slack is {slack}.")
    print("8.62988045e-8 < D((93/100) sqrt(q) || q) < 8.62988046e-8.")


if __name__ == "__main__":
    check_single_windows()
    check_window_positions()
    check_constants()
