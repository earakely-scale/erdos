"""Exact certificates for the interval, periodic sieves and two-scale hosts."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "erdos30" / "b3_slack"))
from constructions import bose, positive_differences, ruzsa, singer


EIGHT_BLOCKS = (55, 62, 30, 53, 62, 64, 28, 46)
TWENTY_TWO_BLOCKS = (62, 61, 58, 56, 74, 71, 49, 32, 4, 0, 7,
                     100, 100, 100, 100, 100, 0, 0, 27, 99, 0, 0)
DIGIT_BASE = 200


def occupied(deletion, step, length):
    """Mean probability that at least one of the sites in a fiber survives."""
    period = len(deletion)
    missed = sum(prod(deletion[(start + j * step) % period] for j in range(length))
                 for start in range(period))
    return 1 - Fraction(missed, period)


def standard_steps(period):
    return sorted({v % period for q in range(period)
                   for v in (q*q + q + 1, q*q - 1, q*(q - 1))})


def best_score(deletion, steps):
    """Return the squared optimum and all tested maximizing integer rows."""
    retention = 1 - sum(deletion, Fraction()) / len(deletion)
    assert retention > 0
    best = Fraction()
    winners = []
    length = 1
    while 1 >= length * retention * best:
        for step in steps:
            score = occupied(deletion, step, length)**2 / (retention * length)
            if score > best:
                best, winners = score, []
            if score == best:
                winners.append((length, step))
        length += 1
    return best, winners


def sqrt_bounds(square, places=6):
    scale = 10**places
    low = isqrt(square.numerator * scale**2 // square.denominator)
    high = low if low**2 * square.denominator == square.numerator * scale**2 else low + 1
    return f"[{low}/{scale}, {high}/{scale}]"


def breakpoints(blocks):
    quarter = Fraction(1, 4)
    ratios = {Fraction(k, blocks*j) for j in range(1, 5) for k in range(1, blocks+1)}
    return sorted({quarter, Fraction(1)} | {t for t in ratios if quarter <= t <= 1})


def block_moments(deletion, t):
    """Exact integrals of the hit probability and its square on [0,t)."""
    blocks = len(deletion)
    k, j = (blocks*t).as_integer_ratio()
    units = blocks*j
    hits = [1 - prod(deletion[x//j] for x in range(a, units, k)) for a in range(k)]
    return Fraction(sum(hits), units), Fraction(sum(y*y for y in hits), units)


def moments_by_intervals(deletion, t):
    """Integrate between the projected boundaries, without using the unit grid."""
    blocks = len(deletion)
    boundaries = {Fraction(i, blocks) - j*t for i in range(blocks+1) for j in range(4)}
    starts = sorted({Fraction(), t} | {s for s in boundaries if 0 < s < t})
    integral = energy = Fraction()
    for a, b in zip(starts, starts[1:]):
        u = (a+b)/2
        sites = [u+j*t for j in range(4) if u+j*t < 1]
        hit = 1 - prod(deletion[int(blocks*x)] for x in sites)
        integral += (b-a)*hit
        energy += (b-a)*hit**2
    return integral, energy


def block_extrema(deletion):
    assert sum(deletion) / len(deletion) == Fraction(1, 2)
    ts = breakpoints(len(deletion))
    mean, square = {}, {}
    for t in ts:
        integral, energy = block_moments(deletion, t)
        assert (integral, energy) == moments_by_intervals(deletion, t)
        mean[t], square[t] = 2 * integral**2 / t, 2 * energy
    # Interpolating the two integrals, before applying the square root,
    # gives the same values as direct sums on an independently refined grid.
    for a, b in zip(ts, ts[1:]):
        mid = (a+b)/2
        ma, ea = block_moments(deletion, a)
        mb, eb = block_moments(deletion, b)
        assert block_moments(deletion, mid) == ((ma+mb)/2, (ea+eb)/2)
    return max((v, t) for t, v in mean.items()), max((v, t) for t, v in square.items())


def digit(value, place, base):
    return (value // base**place) % base


def in_digit_host(x, size):
    if not 0 <= x < size:
        return False
    block = len(TWENTY_TWO_BLOCKS) * x // size
    quarter = 4*x // size
    return digit(x, quarter, DIGIT_BASE) < 2*(100 - TWENTY_TWO_BLOCKS[block])


def digit_host_size(size):
    blocks = len(TWENTY_TWO_BLOCKS)
    cuts = sorted({(size*i + n-1)//n for n in (4, blocks) for i in range(n+1)})
    total = 0
    for a, b in zip(cuts, cuts[1:]):
        place = DIGIT_BASE**(4*a // size)
        threshold = 2*(100 - TWENTY_TWO_BLOCKS[blocks*a // size])
        for end, sign in ((b, 1), (a, -1)):
            periods, tail = divmod(end, DIGIT_BASE * place)
            total += sign * (periods * threshold * place + min(threshold * place, tail))
    return total


def block_certificates():
    eight = tuple(Fraction(n, 100) for n in EIGHT_BLOCKS)
    twenty_two = tuple(Fraction(n, 100) for n in TWENTY_TWO_BLOCKS)
    mean, square = block_extrema(eight)
    assert mean == (Fraction(135421579107, 250000000000), Fraction(3, 8))
    assert square == (Fraction(13822219, 25000000), Fraction(3, 4))
    assert square[0] < Fraction(744, 1000)**2 < Fraction(9, 16)
    print(f"Eight blocks, {len(breakpoints(8))} breakpoints. Near-maximal squared "
          f"{mean[0]} at {mean[1]}, coefficient {sqrt_bounds(mean[0])}.")
    print(f"All sizes squared {square[0]} at {square[1]}, upper coefficient "
          f"{sqrt_bounds(square[0])}.")
    mean, _ = block_extrema(twenty_two)
    assert mean == (Fraction(1, 2), Fraction(1))
    interior = max((2*block_moments(twenty_two, t)[0]**2/t, t)
                   for t in breakpoints(22) if t < 1)
    assert interior == (Fraction(195504581281, 391875000000), Fraction(19, 66))
    assert block_extrema((Fraction(1, 2),) * 4) == ((Fraction(9, 16), Fraction(1, 2)),)*2
    print(f"22 blocks, {len(breakpoints(22))} breakpoints. Near-maximal squared "
          f"{mean[0]} at {mean[1]}, largest other endpoint {interior[0]} at {interior[1]}.")

    for base in (2, 3, 5):
        for places in ((0, 1, 2, 3), (3, 0, 2, 1), (2, 0, 3), (1, 3)):
            for step in (1, base-1, base**2, base**2 + base + 1):
                counts = Counter(tuple(digit(a+j*step, z, base) for j, z in enumerate(places))
                                 for a in range(base**4))
                assert len(counts) == base**len(places)
                assert set(counts.values()) == {base**(4-len(places))}
    for size in (1, 53, 410, 20003):
        assert digit_host_size(size) == sum(in_digit_host(x, size) for x in range(size))
    size = 44 * DIGIT_BASE**4
    assert 2 * digit_host_size(size) == size
    print(f"Checked shifted digit identities and exact host size {size//2} at M={size}")


def finite_deficit():
    """The finite 71/100 bound for (1 - 10^-6)-full templates."""
    period = DIGIT_BASE**4
    assert 128*(period + 1) < 2**38
    eta = Fraction(1, 10**6)
    alpha = Fraction(1, 2**51)
    energy = (1 + alpha) * (2*eta + alpha + Fraction(1, 2**90))
    assert energy < Fraction(1, 700)**2
    assert Fraction(1, 2**322) + Fraction(1, 2**180) + 3*alpha < eta
    assert Fraction(2**39, 2**362) < eta
    sqrt_half_upper = Fraction(707107, 10**6)
    assert sqrt_half_upper**2 > Fraction(1, 2)
    assert (sqrt_half_upper + Fraction(1, 350) + eta)**2 < Fraction(71, 100)**2*(1-eta)
    print("Finite digit host: verified 71/100 at M >= 2^362 and template deficit 10^-6")


def density_comparisons():
    for p in (Fraction(99, 100), Fraction(9, 10), Fraction(1, 2),
              Fraction(1, 4), Fraction(1, 10), Fraction(1, 100)):
        square, winners = best_score((1 - p,), [0])
        print(f"Interval p={p}, L={winners[0][0]}, F in {sqrt_bounds(square)}")
    half = Fraction(1, 2)
    assert best_score((half,), [0]) == (Fraction(9, 16), [(2, 0)])

    single_hole = (Fraction(1, 3),) * 3 + (Fraction(1),)
    square, winners = best_score(single_hole, range(4))
    assert square == Fraction(7, 9)**2 and (2, 1) in winners
    print("Three allowed classes modulo 4 at density 1/2: 7/9")

    # The 14 entries are the deletion probabilities, in physical residue order.
    profile = tuple(Fraction(x, 200) for x in
                    (200, 97, 102, 101, 91, 58, 100, 102, 100, 58, 91, 101, 102, 97))
    steps = standard_steps(14)
    assert steps == [0, 1, 2, 3, 6, 7, 8, 10, 12, 13]
    assert sum(profile) / 14 == half
    best = Fraction(14999, 20000)
    assert best_score(profile, steps) == (best**2, [(2, 7)])
    assert (11**2 + 11 + 1) % 14 == 7
    assert max(occupied(profile, c, 3) for c in steps) <= Fraction(7, 8)
    assert Fraction(3, 4) - best == Fraction(1, 20000)
    assert occupied(profile, 5, 2) == Fraction(213789, 280000)
    assert Fraction(3, 4) / occupied(profile, 5, 2) == Fraction(70000, 71263)
    print("Period 14: step, two-lift occupancy, three-lift occupancy")
    for step in steps:
        print(f"  {step:2d}  {occupied(profile, step, 2)}  {occupied(profile, step, 3)}")

    retention = [1 - x for x in profile]
    mean_square = sum(x*x for x in retention) / 14
    assert mean_square == Fraction(76861, 280000)
    even = sum(retention[::2]) / 7
    odd = sum(retention[1::2]) / 7
    assert (even, odd) == (Fraction(307, 700), Fraction(393, 700))
    assert max(2 * mean_square, even, odd, half) < best**2
    print(f"Best standard section {best}; step 5 would give {occupied(profile, 5, 2)}")
    print(f"Singleton mean square {mean_square}; even/odd retention {even}, {odd}")
    return profile


def sidon(points):
    sums = [a+b for a, b in combinations_with_replacement(points, 2)]
    return len(set(sums)) == len(sums)


def finite_box_sections():
    examples = (
        (list(range(9)), [j + 7*i for i in range(3) for j in range(3)]),
        (list(range(12)), [j + 5*i + 24*k for k in range(2) for i in range(2)
                           for j in range(3)]),
        (list(range(9)), [j + base for base in (0, 13, 41) for j in range(3)]),
    )
    tested = 0
    for interval, host in examples:
        for mask in range(1 << len(interval)):
            points = [j for j in interval if mask >> j & 1]
            if sidon(points):
                assert sidon([host[j] for j in points])
            tested += 1
    assert sidon([0, 2, 3]) and not sidon([0, 2, 4])
    print(f"Checked {tested} subsets under box and progression maps, plus a carry")


def translated_sections(profile):
    """Compare the fiber average with all translations of actual cyclic sets."""
    for construct in (singer, bose, ruzsa):
        for q in (3, 5, 11):
            v, marks = construct(q)
            positive_differences(marks, v)
            for size in (v - 1, 2*v, 2*v + v//3):
                hits = [1 - prod(profile[x % 14] for x in range(a, size, v))
                        for a in range(v)]
                total = sum(sum(hits[(a+t) % v] for a in marks) for t in range(v))
                assert total == len(marks) * sum(hits)
                # Replace the complete period average in each of the two
                # segments by its actual partial period. Each error is < 14/v.
                length, rem = divmod(size, v)
                mixed = ((v - rem) * occupied(profile, v, length)
                         + rem * occupied(profile, v, length + 1)) / v
                assert abs(sum(hits) / v - mixed) <= Fraction(28, v)
                # Pick one surviving representative per template residue.
                retained = [x for x in range(size) if (x*x + 3*x + 1) % 11 < 7]
                first = {x % v: x for x in retained}
                for t in range(v):
                    section = [first[r] for a in marks if (r := (a+t) % v) in first]
                    assert sidon(section)
    print("Checked Singer, Bose–Chowla and Ruzsa translations and lifted pair sums")


def two_scale_moduli():
    checked = 0
    for q in range(2, 80):
        first = q*q + q + 1
        second = q*(q - 1)
        assert gcd(first, second) == gcd(q-1, 3)
        for length in range(2, 9):
            for width in range(3*(length-1)**2 + 1, 320):
                if all(width // gcd(width, v) < length for v in (first, second)):
                    raise AssertionError((q, length, width))
                checked += 1
    assert 133 % 19 == 0 and 110 % 19 != 0
    assert 110 % 11 == 0 and 133 % 11 != 0
    for step, expected in ((133, Fraction(3, 8)), (110, Fraction(7, 16))):
        cells = [divmod(x, 19) for x in (0, step)]
        labels = sorted({key for row, col in cells for key in (("row", row), ("col", col))})
        hits = 0
        for bits in product((0, 1), repeat=len(labels)):
            kept = dict(zip(labels, bits))
            hits += any(kept["row", i] and kept["col", j] for i, j in cells)
        assert Fraction(hits, 2**len(labels)) == expected
    print(f"Checked both template periods on {checked} index/length/width triples")


def window_inequality():
    tested = 0
    size = 11
    for mask in range(1 << size):
        marks = [x for x in range(size) if mask >> x & 1]
        if not sidon(marks):
            continue
        for period in (1, 3, 4):
            for cut in (0, 1, 5, size):
                cells = [[x for x in range(lo, hi) if x % period == residue]
                         for lo, hi in ((0, cut), (cut, size))
                         for residue in range(period)]
                counts = [len(set(c).intersection(marks)) for c in cells]
                for width in (1, 2, 4):
                    lhs = sum(Fraction(k*k, len(c) + width) for k, c in zip(counts, cells))
                    assert lhs <= 1 + Fraction(len(marks) - 1, width)
                    tested += 1
    print(f"Checked {tested} finite window-energy inequalities")


if __name__ == "__main__":
    block_certificates()
    finite_deficit()
    deletion_profile = density_comparisons()
    finite_box_sections()
    translated_sections(deletion_profile)
    two_scale_moduli()
    window_inequality()
