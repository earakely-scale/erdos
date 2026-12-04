"""Exact constants and two finite counterexamples to eight-block stability."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd, isqrt


DENSITY = Q(19, 20)
ROWS = (
    # Target, upper endpoint of collision range, fraction removed, residual count rate.
    (Q(89, 100), Q(21, 50), Q(1, 75), Q(1, 5)),
    (Q(3, 4), Q(3, 10), Q(1, 110), Q(1, 6)),
)

# Coordinates of the two finite witnesses. The verifier only needs the sites.
WITNESSES = (
    (Q(89, 100), Q(19, 20), Q(1, 100), 3272, (
        0, 10, 173, 227, 256, 347, 359, 362, 415, 420, 499, 529, 549,
        624, 704, 710, 800, 907, 916, 918, 941, 942, 958, 1035, 1182,
        1186, 1227, 1245, 2712, 2857, 2912, 2979, 3091, 3110, 3148, 3240,
    )),
    (Q(3, 4), Q(499, 500), Q(1, 300), 15960, (
        0, 106, 279, 297, 469, 541, 834, 933, 1000, 1014, 1383, 1462, 1495,
        1504, 1840, 2193, 2253, 3141, 3166, 3483, 3619, 4297, 4720, 4807,
        5328, 5424, 5569, 5637, 5659, 5845, 6150, 6736, 6772, 7401, 7459,
        7714, 8509, 8659, 8670, 8796, 9087, 9282, 9412, 10279, 10419, 11095,
        11629, 11859, 11865, 12018, 12070, 12187, 12217, 12271, 13335, 13491,
        13675, 13737, 14389, 14481, 14520, 14784, 14907, 15165, 15192, 15267,
        15766,
    )),
)


def sqrt_bounds(value):
    """Enclose a nonnegative rational square root with rational endpoints."""
    scale = 10**12
    low = Q(isqrt(value.numerator * scale**2 // value.denominator), scale)
    high = low if low**2 == value else low + Q(1, scale)
    assert low**2 <= value <= high**2
    return low, high


def floor_thousandths(low, high):
    """Both endpoints must certify the same displayed decimal."""
    mills = low * 1000 // 1
    assert mills == high * 1000 // 1
    return f"{mills // 1000}.{mills % 1000:03d}"


def check_constants():
    a = DENSITY
    excess = a * (1 - a**2) / (2*a**2 - 1)
    assert excess == Q(741, 6440)
    two_lo, two_hi = sqrt_bounds(Q(2))
    assert excess * two_hi < Q(1, 6)
    assert (Q(33, 100) - Q(1, 6)) / 2 > Q(3, 40) > Q(1, 20)
    root_lo, root_hi = sqrt_bounds(1 - a**2)
    half_lo, half_hi = (a + root_lo)/2, (a + root_hi)/2

    # log(x) > 2(x-1)/(x+1) for x>1, by the positive odd-power series.
    assert Q(33, 100) * Q(2, 3) > Q(1, 5)
    p_max = Q(18, 25)
    two_hit = 1 - (1 - p_max)**2
    cap = two_hit * (1 + Q(96, 2000)) * Q(101, 100)
    assert two_hit == Q(576, 625)
    assert cap == Q(975495168, 10**9)
    deletion = [Q(d, 100) for d in (55, 62, 30, 53, 62, 64, 28, 46)]
    assert p_max == 1 - min(deletion)
    miss = min(deletion[i]*deletion[j] for j in range(4, 8) for i in range(j-3))
    assert miss == deletion[2]*deletion[6] == Q(21, 250)
    local_cap = (1 - miss) * (1 + Q(35, 4*135)) * Q(201, 200)
    assert local_cap == Q(352889, 360000)
    for c, period_ratio, cover_fraction, count_rate in ROWS:
        beta_lo, beta_hi = sqrt_bounds(c**2 / 2)
        mobile_share = min(1, 2/c**2 - 2)
        switch_lo, switch_hi = beta_lo * mobile_share, beta_hi * mobile_share
        assert switch_lo > Q(33, 100)
        third_lo, third_hi = sqrt_bounds(c**2 / 3)
        small = (beta_lo - third_hi, beta_hi - third_lo)
        natural = (beta_lo - c*half_hi, beta_hi - c*half_lo)
        others = ((switch_lo - excess*two_hi)/2, (switch_hi - excess*two_lo)/2)
        assert min(small[0], natural[0], others[0]) > Q(1, 20)
        assert beta_lo - cover_fraction > a * sqrt_bounds(period_ratio)[1]
        assert cover_fraction < Q(1, 20)
        assert (1 - max(cap, local_cap)) * beta_lo > Q(1, 100)
        assert beta_lo * 2 * (1 - p_max)/(1 + p_max) > count_rate
        values = [(switch_lo, switch_hi), small, natural, others]
        print(f"c={c}: mobile labels, small periods, natural period, other periods =",
              ", ".join(floor_thousandths(*bounds) for bounds in values))
    print(f"Replacement caps on mean hits divided by k: {cap} and {local_cap}.")


def bitset(values):
    """Bits at the specified distinct nonnegative integers."""
    return sum(1 << x for x in values)


def elements(bits):
    while bits:
        lowest = bits & -bits
        yield lowest.bit_length() - 1
        bits ^= lowest


def residues(bits, v):
    """Reduce a set of nonnegative integers modulo v."""
    mask = (1 << v) - 1
    result = 0
    while bits:
        result |= bits & mask
        bits >>= v
    return result


def extension_bound(sites, v, sums, differences):
    """Upper bound on extra residues in a cyclic Sidon extension of these sites."""
    mask = (1 << v) - 1
    # Right-shifting two copies by j and keeping the low v bits translates by -j.
    sums_twice = sums | (sums << v)
    differences_twice = differences | (differences << v)
    possible = mask
    for r in sites:
        possible &= ~(sums_twice >> (r % v))
    possible = bitset(x for x in elements(possible) if ((sums >> (2*x % v)) & 1) == 0)

    groups = 0
    while possible:
        groups += 1
        same_group = possible
        while same_group:
            first = same_group & -same_group
            x = first.bit_length() - 1
            possible ^= first
            # Each remaining member of this group must conflict with every one selected.
            sum_conflicts = sums_twice >> x
            difference_conflicts = differences_twice >> ((-x) % v)
            same_group &= (sum_conflicts | difference_conflicts) & possible
    return groups


def check_witness(c, density, edits, size, sites):
    k = len(sites)
    assert size % 2 == 0 and (k-1)**2 < c**2 * size/2 <= k**2
    assert edits**2 * size < 1  # The template must admit the entire set as a section.
    assert tuple(sorted(set(sites))) == sites and 0 <= sites[0] <= sites[-1] < size
    pair_count = k*(k+1)//2
    integer_sums = {x+y for x, y in combinations_with_replacement(sites, 2)}
    assert len(integer_sums) == pair_count
    assert gcd(*(x-sites[0] for x in sites)) == 1
    triples = Counter(x+y-z for x, y, z in product(sites, repeat=3))
    span = set(range(sites[0], sites[-1]+1)).difference(sites)
    poor = sum(triples[x]**4 < size for x in span)
    assert 25 * poor**2 > size

    sum_bits = bitset(integer_sums)
    # A nonnegative offset lets the same folding procedure handle signed differences.
    difference_bits = bitset({size + x-y for x in sites for y in sites if x != y})
    shortfalls = []
    for v in range(k*(k-1)+1, 2*size+1):  # Smaller periods have too few differences.
        sums = residues(sum_bits, v)
        if sums.bit_count() < pair_count:
            continue
        shifted = residues(difference_bits, v)
        differences = ((shifted | (shifted << v)) >> (size % v)) & ((1 << v) - 1)
        assert differences.bit_count() == k*(k-1) and differences & 1 == 0
        minimum = isqrt(density.numerator**2 * v // density.denominator**2)
        if (density.denominator * minimum)**2 < density.numerator**2 * v:
            minimum += 1
        need = minimum - k
        bound = extension_bound(sites, v, sums, differences)
        assert bound < need, (c, v, bound, need)
        shortfalls.append(need - bound)
    print(f"c={c}: M={size}, k={k}, {poor} poorly represented sites in the span, "
          f"{len(shortfalls)} clean projections, smallest template shortfall {min(shortfalls)}, "
          f"all {2*size} periods excluded.")


if __name__ == "__main__":
    check_constants()
    for witness in WITNESSES:
        check_witness(*witness)
