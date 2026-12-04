"""Rational certificates for the eight-block Sidon container bounds."""

from collections import Counter
from fractions import Fraction as Q
import importlib.util
from itertools import combinations, combinations_with_replacement
from math import ceil, comb, isqrt, prod
from pathlib import Path


def load_check(directory):
    path = Path(__file__).resolve().parents[1] / directory / "check.py"
    spec = importlib.util.spec_from_file_location(directory.replace("-", "_"), path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


host = load_check("upper-hosts")
DELETION = tuple(Q(p, 100) for p in host.EIGHT_BLOCKS)
ROWS = (
    # Template density, last period ratio, section bound, edits / sqrt(M), target
    (Q(19, 20), Q(2), Q(7, 8), Q(1, 100), Q(89, 100)),
    (Q(499, 500), Q(2), Q(149, 200), Q(1, 300), Q(3, 4)),
    (Q(77, 80), Q(3, 10), Q(373, 500), Q(1, 400), Q(3, 4)),
)


def sqrt_up(value):
    """A rational upper enclosure with error below 10^-12."""
    scale = 10**12
    scaled = value.numerator * scale**2
    root = isqrt(scaled // value.denominator)
    if root**2 * value.denominator < scaled:
        root += 1
    return Q(root, scale)


def excess(density):
    return density * (1 - density**2) / (2 * density**2 - 1)


def highest_hit(t):
    """Maximum over fibers, including the half-open cell endpoints."""
    cuts = {Q(0), t}
    for i in range(9):
        for j in range(4):
            cut = Q(i, 8) - j*t
            if 0 < cut < t:
                cuts.add(cut)
    return max(
        1 - prod(DELETION[int(8*(u + j*t))] for j in range(4) if u + j*t < 1)
        for u in cuts if u < t
    )


def ratio_cells():
    """Enclose the moments throughout each cell using their affine pieces."""
    knots = sorted(set(host.breakpoints(8)) | {row[1] for row in ROWS})
    moments = {t: host.block_moments(DELETION, t) for t in knots}
    for left, right in zip(knots, knots[1:]):
        first, second = moments[left]
        end_first, end_second = moments[right]
        max_hit = max(highest_hit(t) for t in (left, (left + right)/2, right))
        count = ceil(1024 * (right - left))
        width = (right - left) / count
        first_step = (end_first - first) / count
        second_step = (end_second - second) / count
        intercept = first - left*first_step/width
        for index in range(count):
            x = left + index*width
            y = x + width
            next_first = first + first_step
            next_second = second + second_step
            mean_square = max(first**2/x, next_first**2/y)
            variance = max(second - first**2/x, next_second - next_first**2/y)
            variance += intercept**2 * width**2 / (4*x**2*y)
            yield (
                y, sqrt_up(2*mean_square), sqrt_up(2*variance),
                sqrt_up(2*y), max_hit,
            )
            first, second = next_first, next_second


def certify_bounds():
    knots = host.breakpoints(8)
    energy = max((2*host.block_moments(DELETION, t)[1], t) for t in knots)
    assert energy == (Q(13822219, 25000000), Q(3, 4))
    assert sum(DELETION) / len(DELETION) == Q(1, 2)
    max_retention = max(1 - d for d in DELETION)
    assert max_retention == Q(18, 25)
    print(f"Prescribed templates: squared coefficient {energy[0]} at t={energy[1]}")

    cells = list(ratio_cells())
    for density, last, bound, edits, target in ROWS:
        spread = sqrt_up(1 - density**2)
        extra = excess(density)
        upper = max(
            min(cap, density*mean + spread*deviation + extra*max_hit*cap)
            for y, mean, deviation, cap, max_hit in cells if y <= last
        )
        assert upper < bound
        assert Q(1, 2) < bound**2  # periods shorter than M/4
        assert bound + sqrt_up(Q(2))*edits < target
        assert max_retention * (target + sqrt_up(Q(2))/5) < target
        upper_millionths = ceil(upper * 10**6)
        print(
            f"a={density}, t<={last}: certificate <= {upper_millionths}/1000000 "
            f"< {bound}; edits {edits} give < {target}"
        )

    # A hitting set of this size leaves enough marks to supply its own template.
    for density, last, edits, target in (
        (Q(19, 20), Q(21, 50), Q(1, 100), Q(89, 100)),
        (Q(77, 80), Q(3, 10), Q(1, 400), Q(3, 4)),
    ):
        assert density*sqrt_up(last) + edits < target/sqrt_up(Q(2))
        print(f"At t<={last}, matching size > sqrt(M)*{edits/4} for target {target}")

    earlier_size = 1 + Q(359, 10*135)
    assert (earlier_size, max_retention * earlier_size) == (Q(1709, 1350), Q(1709, 1875))
    interval_size = 1 + Q(35, 4*135)
    retained_size = max_retention * interval_size
    assert (interval_size, retained_size) == (Q(115, 108), Q(23, 30))
    pair_hit = 1 - min(DELETION)**2
    fiber_mean = pair_hit * interval_size * Q(501, 500)
    assert (pair_hit, fiber_mean) == (Q(576, 625), Q(15364, 15625))
    for _, _, _, edits, target in ROWS[:2]:
        assert (1 - fiber_mean)**2 * target**2 / 2 > edits**2
    print(f"Two sites per label: mean <= {fiber_mean} k, below the required hits in both rows")

    log_lower = 2 * (1 - max_retention) / (1 + max_retention)
    assert log_lower == Q(14, 43)
    for target, edits, rate, length, margin, lifts, distance in (
        (Q(89, 100), Q(1, 10), Q(1, 5), Q(2, 3), Q(2267, 540000), 2, Q(31, 100)),
        (Q(3, 4), Q(1, 225), Q(1, 6), Q(19, 40), Q(37, 18000), 3, Q(35, 100)),
    ):
        beta_sq = target**2 / 2
        assert sqrt_up(energy[0]) + sqrt_up(Q(2))*edits < target
        assert rate**2 < beta_sq*log_lower**2
        assert beta_sq - length*retained_size**2 == margin > 0
        assert lifts*beta_sq < 1
        assert distance**2 < beta_sq*(1 - Q(1, lifts))**2
        print(
            f"Target {target}: prescribed edits {edits}, residual rate {rate}, "
            f"progression length <= {length} M, fixed-site distance > {distance} sqrt(M)"
        )


def check_arc_caps(density, small_period, middle_length, large_period, required):
    """Three bounds on template marks, in units of the square root of the label length."""
    max_share = 1 / large_period
    assert max_share < density**2  # Endpoint maximizing the unit-vector inner product
    wide_cap = density*sqrt_up(max_share) + sqrt_up(1-density**2)*sqrt_up(1-max_share)
    caps = (sqrt_up(small_period), sqrt_up(middle_length), wide_cap)
    assert max(caps) < required
    return tuple(ceil(cap * 10**6) for cap in caps)


def check_interval_obstructions():
    """Certify the gap, arc lengths and strict edit margins for the separated intervals."""
    width, spacing = Q(1, 3), Q(16, 15)
    span = 2*spacing + width
    assert span == Q(37, 15) and spacing - 3*width == Q(1, 15)
    small, large = Q(9, 10), Q(4, 3)
    largest_offset = max(abs(spacing - small), abs(spacing - large))
    middle = width + 2*largest_offset
    assert largest_offset == Q(4, 15) and middle == Q(13, 15)
    required = Q(49, 50)
    caps = check_arc_caps(ROWS[0][0], small, middle, large, required)
    for _, _, _, edits, target in ROWS[:2]:
        beta_sq = target**2 / 2
        assert span * beta_sq < 1
        assert edits**2 < (1 - required)**2 * beta_sq
        assert Q(1, 2) < 2 * beta_sq < 1  # Paired-lift period (2W-1)/M in the limit
    print(f"Three intervals: upper bounds {caps} / 1000000, all below {required} in both rows")

    density, _, _, edits, target = ROWS[1]
    beta_sq = target**2 / 2
    width = Q(1, 2)
    spacing = 1 / beta_sq - width
    assert spacing == Q(55, 18) and (spacing - 3*width)*beta_sq == Q(7, 16)
    small, large = Q(19, 20), Q(16, 15)
    largest_offset = max(abs(spacing - 3*small), abs(spacing - 3*large))
    middle = width + largest_offset
    assert middle == Q(127, 180)
    required = Q(99, 100)
    assert edits**2 < (1 - required)**2 * beta_sq
    caps = check_arc_caps(density, small, middle, large, required)
    print(f"Two intervals: upper bounds {caps} / 1000000, all below {required} at c={target}")


def check_residual_obstruction():
    """Certify the entropy lower bound and the shared occupancy bound in Proposition 3b."""
    density, _, _, edits, target = ROWS[1]
    beta_sq = target**2 / 2
    beta_lower = target / sqrt_up(Q(2))
    ruler_sq = Q(2, 3)  # limiting d²/M
    tau_sq = beta_sq / ruler_sq  # limiting k²/d²
    assert tau_sq == Q(27, 64)
    ruler_lower = ruler_sq / sqrt_up(ruler_sq)
    assert sqrt_up(beta_sq) + Q(1, 5) < ruler_lower
    assert Q(1, 2) + edits < beta_lower
    assert sqrt_up(ruler_sq)/2 + edits < beta_lower
    assert edits < Q(1, 20) < beta_lower/10

    arc_cap = sqrt_up(Q(3, 4))
    wide_cap = density*sqrt_up(Q(2, 3)) + sqrt_up(1-density**2)*sqrt_up(Q(1, 3))
    assert wide_cap**2 < Q(3, 4)
    assert arc_cap + sqrt_up(Q(3))*excess(density) < Q(9, 10)
    length_factor = Q(501, 500)
    interval_size = Q(115, 108)
    assert length_factor**2 * tau_sq < Q(1, 2)
    assert interval_size * length_factor * sqrt_up(tau_sq) < Q(7, 10)
    assert (1 + Q(96, 2000))**2 / 2 < Q(3, 4)**2  # digit fibers over at most M/3 + O(1) labels

    thirds = ((Q(0), Q(1, 3)), (Q(2, 3), Q(1)))
    shares = [
        sum(max(0, min(Q(i+1, 8), hi) - max(Q(i, 8), lo)) for lo, hi in thirds) / ruler_sq
        for i in range(8)
    ]
    multiplicities = [16*x for x in shares]
    assert multiplicities == [3, 3, 2, 0, 0, 2, 3, 3]
    retention = [1-p for p in DELETION]
    assert prod(p**int(n) for p, n in zip(retention, multiplicities)) > Q(1, 2)**16
    assert Q(1, 4) < tau_sq < Q(13, 20)**2
    assert 20**20 > 13**13 * 7**7 * 2**18
    assert ruler_sq > Q(4, 5)**2

    mean = sum(w*p for w, p in zip(shares, retention))
    half_range = (max(retention) - min(retention)) / 2
    assert (mean, half_range) == (Q(839, 1600), Q(9, 50))
    dense = Q(134, 135)
    cover_mean = sqrt_up(ruler_sq) * (
        mean + half_range*sqrt_up(1-dense**2) + max(retention)*(interval_size-dense)
    )
    assert cover_mean < Q(49, 100)
    z = Q(17, 16)
    log_z_lower = 2*(z-1)/(z+1)
    assert (z-1)/2 - beta_lower*log_z_lower < -Q(1, 1200)
    print(
        "c=3/4: individual residual weight > 2^(sqrt(M)/5); "
        f"split-ruler cover mean <= ({ceil(cover_mean*10**6)}/1000000 + o(1)) sqrt(M); "
        "each occupancy cost <= exp(-sqrt(M)/1200)"
    )


def check_split_ruler_weight():
    """Exact finite first moment and union probability for anchored subsets of one ruler."""
    period, marks = host.singer(43)
    start = next(x for x in marks if (x + 1) % period in marks)
    labels = sorted((x-start) % period for x in marks)
    length = (period + 1)//2
    size = 3*length + length % 2
    sites = [x if x < length else x + length for x in labels]
    anchors = {0, 1, max(sites)}
    assert anchors.issubset(sites)
    sums = {x+y for x, y in combinations_with_replacement(sites, 2)}
    assert len(sums) == len(sites)*(len(sites)+1)//2
    k = 29
    assert (size, len(sites)) == (2842, 44) and (k-1)**2 < Q(9, 32)*size <= k**2

    anchor_prob = Q(1)
    subset_weights = [Q(1)]
    hit_probs = [Q(1)]
    for x in sites:
        p = 1 - DELETION[8*x//size]
        if x in anchors:
            anchor_prob *= p
            continue
        # Coefficients of the products of (1+pz) and (1-p+pz), respectively.
        subset_weights = [a + p*b for a, b in zip(subset_weights+[0], [0]+subset_weights)]
        hit_probs = [(1-p)*a + p*b for a, b in zip(hit_probs+[0], [0]+hit_probs)]
    needed = k - len(anchors)
    mass = anchor_prob * subset_weights[needed]
    union_prob = anchor_prob * sum(hit_probs[needed:])
    assert subset_weights[needed] == sum(
        comb(j, needed)*hit_probs[j] for j in range(needed, len(hit_probs))
    )
    assert sum(hit_probs) == 1 and 68 < mass < 69
    assert Q(6263, 10**6) < union_prob < Q(6264, 10**6)
    print(
        f"M={size}, d={len(sites)}, k={k}: anchored first moment in (68, 69), "
        f"union probability <= {ceil(union_prob*10**6)}/1000000"
    )


def check_finite_interval_witness():
    """One three-interval witness, at the exact target size for both hosts."""
    k = 60
    labels = []
    for i in range(k):
        representative = i + k * ((i - pow(2, i, 61)) % 61)
        labels.append((representative - 778) % 3660)
    assert len(set(labels)) == k and min(labels) == 0 and max(labels) < 3600
    label_sums = {(x + y) % 3660 for x, y in combinations_with_replacement(labels, 2)}
    assert len(label_sums) == k*(k+1)//2 and k**2 == 3600
    sites = tuple(sorted((x // 1200)*3840 + x % 1200 for x in labels))
    assert sites[0] == 0 and sites[-1] == 8628
    small_size, large_size = 9088, 12800
    first_density, _, _, first_edits, first_target = ROWS[0]
    second_density, _, _, second_edits, second_target = ROWS[1]
    assert first_density <= second_density
    # With fewer than one edit the existing verifier checks every period directly.
    verifier = load_check("upper-structured-stability")
    verifier.check_witness(first_target, first_density, first_edits, small_size, sites)

    assert (k-1)**2 < second_target**2 * large_size/2 <= k**2
    assert second_edits**2 * large_size < 1
    triples = Counter(s + t - u for s in sites for t in sites for u in sites)
    unused = set(range(sites[-1] + 1)).difference(sites)
    poor_counts = tuple(
        sum(triples[x]**4 < size for x in unused) for size in (small_size, large_size)
    )
    assert poor_counts == (3570, 3870) and 25 * poor_counts[1]**2 > large_size

    # No extra pair in a cyclic extension may use a difference of the 60 fixed sites.
    window = 400
    used = {s - t for s in sites for t in sites if s > t}
    off_diagonal = 2 * sum(window - d for d in range(1, window) if d not in used)
    assert off_diagonal == 16982
    margins = []
    for v in range(2*small_size + 1, 2*large_size + 1):
        need_squared = second_density**2 * v
        template_size = isqrt(need_squared.numerator // need_squared.denominator)
        if template_size**2 < need_squared:
            template_size += 1
        extra = template_size - k
        assert extra > 0 and 2*window < v
        margins.append((window*extra)**2 - v*(window*extra + off_diagonal))
    least_margin = min(margins)
    assert least_margin == 40323364
    print(
        f"Same seed at c={second_target}, M={large_size}, {poor_counts[1]} poor sites, "
        f"all {2*large_size} periods excluded, minimum window margin {least_margin}"
    )


def check_cyclic_counts():
    """Exercise the signed count, Cauchy bound and repeated summands in small groups."""
    tested = 0
    for v in range(3, 16):
        for k in range(2, isqrt(v) + 2):
            for seed in combinations(range(v), k):
                sums = {(s + u) % v for s, u in combinations_with_replacement(seed, 2)}
                if len(sums) != k*(k + 1)//2:
                    continue
                used = {(s - u) % v for s in seed for u in seed if s != u}
                missing = set(range(1, v)) - used
                assert len(missing) == v - 1 - k*(k - 1)
                triples = Counter((s + u - w) % v for s in seed for u in seed for w in seed)
                outside = set(range(v)) - set(seed)
                for x in outside:
                    assert triples[x] == k - sum((s - x) % v in missing for s in seed)
                for threshold in range(1, k + 1):
                    bad = {x for x in outside if triples[x] < threshold}
                    b = len(bad)
                    freq = Counter((s - x) % v for x in bad for s in seed)
                    total = sum(freq[d] for d in missing)
                    squares = sum(freq[d]**2 for d in missing)
                    assert (k - threshold)*b <= total
                    assert total**2 <= len(missing)*squares
                    assert squares <= total + b*(b - 1)
                    gap = (k - threshold)**2 - len(missing)
                    if gap > 0:
                        assert gap*b <= len(missing)*(k - threshold)
                tested += 1
    print(f"Signed cyclic counts and finite exception bounds checked on {tested} Sidon seeds")


if __name__ == "__main__":
    certify_bounds()
    check_interval_obstructions()
    check_residual_obstruction()
    check_split_ruler_weight()
    check_cyclic_counts()
    check_finite_interval_witness()
