"""Independent exact checks for the complementary endpoint weights in NOTES.md.

Run with Python 3 and NumPy. Floating point is used only to suggest a vector.
The two box sums, energies, node score floors and final inequalities used to
accept it are all integer computations. No other checker or data is imported.
"""

import argparse
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, floor

import numpy as np


Q = 24
WIDTH = 5 * Q
HEIGHTS = (1000, 650, 463, 330, 228, 146, 77, 16, 0)
PROFILE_DEN = 12000
KERNEL_DEN = 6000
SCALE = 2**24
MASS_DEN = 100000
S = F(7999, 1000)
TARGET_EXCESS = F(15, 1000)
# On the grid 6000 W(d/24) = 7 (120-|d|)_+ + 43200 [d=0].
BROAD = 7
DIAGONAL = 43200


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def grid_weights(distances):
    d = np.abs(distances)
    return BROAD * np.maximum(WIDTH - d, 0) + DIAGONAL * (d == 0)


def left_profile(distance):
    """Profile in units of 1/12000 at nonnegative integer mesh distances."""
    steps = Q // 2
    index, remainder = np.divmod(np.minimum(distance, 4 * Q), steps)
    heights = np.array(HEIGHTS + (0,), dtype=np.int64)
    return (steps - remainder) * heights[index] + remainder * heights[index + 1]


def window_sums(x, width):
    prefix = np.empty(len(x) + 1, dtype=x.dtype)
    prefix[0] = 0
    np.cumsum(x, out=prefix[1:])
    return prefix[width:] - prefix[:-width]


def boxes(x):
    # B x, where B has the zero-extended indicators of [j,j+120) as columns.
    return window_sums(np.pad(x, WIDTH - 1), WIDTH)


def gram_numerator(x):
    return BROAD * window_sums(boxes(x), WIDTH) + DIAGONAL * x


def sum_squares(x):
    # A whole dot product can exceed int64. Each list entry is a Python int.
    return sum(v * v for v in x.tolist())


def gram_energy(x, bx):
    return BROAD * sum_squares(bx) + DIAGONAL * sum_squares(x)


def check_size(x):
    # With these bounds, even a prefix of all window sums fits in int64:
    # (2401+119)*120*2^24 < 2^43. A Gram coordinate has size <= 144000*2^24.
    check(len(x) <= 2401 and np.all((-SCALE <= x) & (x <= SCALE)),
          "integer vector out of range")


def simplex(v, mass):
    """Euclidean projection onto nonnegative vectors with the prescribed sum."""
    level = (v.sum() - mass) / len(v)
    for _ in range(len(v)):
        positive = np.maximum(v - level, 0.)
        error = positive.sum() - mass
        if abs(error) < 5e-13:
            return positive
        level += error / np.count_nonzero(positive)
    raise ArithmeticError("simplex projection stalled")


def suggest(z, start, mass):
    # Eigenvalues of G lie in [7.2,24] (Gram lower bound and maximum row sum).
    # 2/(24+7.2) is a contractive projected-gradient step without momentum.
    a = start
    for _ in range(60):
        candidate = simplex(a - (gram_numerator(a) / KERNEL_DEN + z) / 15.6, mass)
        if np.max(np.abs(candidate - a)) < 3e-13:
            return candidate
        a = candidate
    return a


class Dual:
    """Use integer charges c/SCALE in the supporting-plane inequality (3)."""

    def __init__(self, proposed, R):
        self.proposed = proposed
        c = np.rint(proposed * SCALE).astype(np.int64)
        check_size(c)
        bx = boxes(c)
        self.potential = BROAD * window_sums(bx, WIDTH) + DIAGONAL * c
        energy = gram_energy(c, bx)
        self.mass_num = (R - 1) * MASS_DEN - 1
        self.den = MASS_DEN * KERNEL_DEN * SCALE**2
        self.cost = MASS_DEN * energy + floor((R + TARGET_EXCESS) * self.den)

    def excess(self, score):
        # score/SCALE is a lower bound on Z. lnum/(6000*SCALE) is l.
        lnum = int((self.potential + KERNEL_DEN * score).min())
        return 2 * self.mass_num * SCALE * lnum - self.cost


class Center:
    def __init__(self, R, i):
        self.R = R
        self.i = i
        nodes = np.arange(R * Q + 1, dtype=np.int64)
        self.offsets = nodes - i
        self.weights = grid_weights(self.offsets)
        psi = left_profile(np.minimum(nodes, R * Q - nodes))
        self.f = int(psi[max(0, i - 1):i + 2].min())
        self.factor = F(S * SCALE, 2 * KERNEL_DEN * PROFILE_DEN)
        # SCORE = floor(s * W * coefficient * 2^24). After cancelling
        # denominators the largest numerator is below 2^55.
        bound = self.factor.numerator * int(self.weights.max()) * (2 * PROFILE_DEN)
        check(bound < 2**63, "node score can overflow int64")

    def scores(self, coefficient):
        return (self.factor.numerator * self.weights * coefficient) // self.factor.denominator

    def block_scores(self, direction, lo, hi):
        # p is the inward distance in mesh steps from the peak to the center.
        # At this node r=p+direction*(j-i), for every integer p in [lo,hi].
        signed = direction * self.offsets
        least = lo + signed
        greatest = hi + signed
        max_profile = left_profile(np.maximum(least - 2, 0))
        coefficient = np.where(greatest < 0, 2 * PROFILE_DEN,
                               PROFILE_DEN + self.f - max_profile)
        return self.scores(coefficient)

    def certify(self):
        mass = self.R - 1
        neutral = self.scores(PROFILE_DEN + self.f)
        uniform = np.full(len(neutral), mass / len(neutral))
        initial = Dual(suggest(neutral / SCALE, uniform, mass), self.R)
        least_excess = initial.excess(neutral)
        check(least_excess > 0, (self.R, self.i, "no endpoint"))
        terminal = 0
        radius = WIDTH + 4 * Q + 3  # 120+99; the last envelope ordinate is zero
        for direction in (-1, 1):
            covered = np.zeros(radius + 1, dtype=np.int64)
            pending = [(0, radius, initial)]
            while pending:
                lo, hi, dual = pending.pop()
                z = self.block_scores(direction, lo, hi)
                margin = dual.excess(z)
                if margin <= 0 and hi - lo <= Q:
                    dual = Dual(suggest(z / SCALE, dual.proposed, mass), self.R)
                    margin = dual.excess(z)
                if margin > 0:
                    covered[lo:hi+1] += 1
                    least_excess = min(least_excess, margin)
                    terminal += 1
                    continue
                check(lo < hi, (self.R, self.i, direction, lo, hi, "failed singleton"))
                # Bisect in increasing peak coordinate k. In the inward-distance
                # coordinate p, the right-facing direction reverses the halves.
                size = hi - lo + 1
                cut = lo + (size + (direction == -1)) // 2
                pending.extend(((lo, cut - 1, dual), (cut, hi, dual)))
            check(np.all(covered == 1), (self.R, self.i, direction, "peak coverage"))
        return terminal, F(least_excess, initial.den)


def check_primal():
    R, center = 32, Q // 2
    nodes = np.arange(1, R * Q, dtype=np.int64)
    weights = grid_weights(nodes - center)
    psi_t = int(left_profile(np.array([center]))[0])
    psi_image = left_profile(np.minimum(nodes + 1, R * Q - nodes - 1))
    cases = ((S, False, F(319, 10)), (F(7), True, F(3199, 100)))
    for s, transfer, ceiling in cases:
        coefficient = PROFILE_DEN + (psi_t - psi_image if transfer else 0)
        numerator = s.numerator * weights * coefficient
        denominator = s.denominator * 2 * KERNEL_DEN * PROFILE_DEN
        mass = R - 1
        floors = np.array([n * SCALE // denominator for n in numerator.tolist()])
        a = suggest(floors / SCALE, np.full(len(nodes), mass / len(nodes)), mass)
        counts = np.rint(SCALE * a).astype(np.int64)
        counts[np.argmax(counts)] += mass * SCALE - counts.sum()
        check_size(counts)
        check(min(counts) >= 0 and counts.sum() == mass * SCALE, "invalid primal mass")
        energy = F(gram_energy(counts, boxes(counts)), KERNEL_DEN * SCALE**2)
        # Evaluate (1) with the true scores, including the non-dyadic part.
        linear = sum(x * y for x, y in zip(counts.tolist(), numerator.tolist()))
        value = energy + F(2 * linear, SCALE * denominator)
        check(value < ceiling, (s, value, ceiling))
        print(f"primal s={s}, endpoint={transfer}, mass={mass}, value={value} < {ceiling}")
        digest = sha256(",".join(map(str, counts.tolist())).encode("ascii")).hexdigest()
        print(f"interior mass numerators SHA-256 {digest}")


def check_kernel():
    sample = np.arange(137, dtype=np.int64) % 11 - 5
    jj = np.arange(len(sample))
    dense = grid_weights(jj[:, None] - jj)
    check(np.array_equal(gram_numerator(sample), dense @ sample), "kernel product")
    check(gram_energy(sample, boxes(sample)) == sample @ dense @ sample, "Gram energy")
    check(sum(grid_weights(np.arange(-WIDTH, WIDTH + 1)).tolist()) == Q * KERNEL_DEN,
          "kernel integral on the grid")


def check_rounding():
    """Exercise the real-to-grid comparison at endpoints, outside and at both tent knots."""
    R = 32

    def kernel(d):
        return F(7, 50) * max(0, 1 - abs(d)/5) + F(36, 5) * max(0, 1 - Q*abs(d))

    def psi(x):
        x = min(x, R - x)
        if not 0 <= x < 4:
            return 0
        j = floor(2*x)
        h = 2*x - j
        return ((1-h)*HEIGHTS[j] + h*HEIGHTS[j+1]) * F(1, 1000)

    def score(t, y, image):
        w = kernel(y - t)
        return w * (1 + psi(t) - psi(image)) / 2 if 0 <= image <= R else w

    for sign, shift in ((1, F(-1, 4)), (-1, F(5, 2))):
        t, y = F(1, 2), F(3, 2)
        partner, seed = sign*y + shift, sign*t + shift
        check(len({t, y, partner, seed}) == 4, "sample has coincident endpoints")
        reverse_image = sign * (seed - shift)
        check(score(t, y, partner) + score(partner, seed, reverse_image) == kernel(y - t),
              "complementary incidences")

    centers = {}
    kinks = (F(-501, 100), F(-5), F(-119, 24), F(-1, 24), F(-1, 37), F(0),
             F(1, 37), F(1, 24), F(119, 24), F(5), F(501, 100))
    trials = 0
    for t in (F(0), F(17, 37), F(841, 53), R - F(37, 61), F(R)):
        for d in kinks:
            y = t + d
            if not 0 <= y <= R:
                continue
            cuts = sorted({F(0), F(1), (-Q*t) % 1, (-Q*y) % 1})
            for image_t in (F(0), F(13, 37), F(R, 2), R - F(13, 37), F(R)):
                for sign in (-1, 1):
                    mean_weight = mean_score = F(0)
                    for v0, v1 in zip(cuts, cuts[1:]):
                        shift = (v0 + v1)/2
                        i, j = floor(Q*t + shift), floor(Q*y + shift)
                        if i not in centers:
                            centers[i] = Center(R, i)
                        row = centers[i]
                        score_table = row.scores(PROFILE_DEN + row.f)
                        if image_t <= 9 or image_t >= R - 9:
                            endpoint = 0 if image_t <= 9 else R
                            direction = sign if endpoint == 0 else -sign
                            peak = t + sign * (endpoint - image_t)
                            k = floor(Q*peak) if direction == 1 else ceil(Q*peak)
                            depth = direction * (i - k)
                            check(depth >= 0, "peak on the wrong side of center")
                            if depth <= WIDTH + 4*Q + 3:
                                score_table = row.block_scores(direction, depth, depth)
                        mean_weight += (v1 - v0) * F(int(row.weights[j]), KERNEL_DEN)
                        mean_score += (v1 - v0) * F(int(score_table[j]), SCALE)
                    check(mean_weight == kernel(d), "common-shift interpolation")
                    check(mean_score <= S * score(t, y, image_t + sign*d), "node score")
                    trials += 1
    print(f"two complementary pairs and {trials} rational rounding cases passed")


def check_incidence(R, A0):
    m = 2**240
    eps = F(1, 1250)
    bmax, h, D = (F(1, 3), 18, 183) if R == 32 else (F(1, 10), 12, 49)
    check(m >= 10**14 * R**2, "input cover threshold")
    check((S + eps) / R + F(1, m) < bmax, "initial number of outsiders")
    check(R * (3 * bmax * (1 + bmax))**2 / h**4 < eps, "set-aside outsiders")
    check(F(32 * A0 * R, 2**30) < F(1, MASS_DEN), "seed mass loss")
    # Collect the inherited incidence bound in units of m^(15/8).
    edge = F(101 * A0, 200)
    quad = A0 * F(101, 100)**3
    discarded = (4 * h * edge + 13 * edge / 2**180 + F(6, 2**90)
                 + 48 * quad / 2**120 + 2 * bmax / 2**210)
    check(discarded < D, "discard allowance")
    w_zero = F(367, 50)
    check(w_zero == F(int(grid_weights(0)), KERNEL_DEN), "diagonal weight")
    error = R**2 * w_zero * (F(1, m) + F(2 * D, 2**30))
    check(error < F(14, 1000), "upper count error")
    check(S + eps - 1 + F(R, m) < 7, "final container size")
    print(f"R={R}, discard < {D}, count error < {ceil(error * 10**8)}/10^8")


def upper_root(value, degree):
    """Upper dyadic enclosure of value^(1/degree), by integer bisection."""
    scale = 2**160
    target = ceil(value * scale**degree)
    low, high = 0, 1 << ((target.bit_length() + degree - 1) // degree)
    while low < high:
        mid = (low + high) // 2
        if mid**degree >= target:
            high = mid
        else:
            low = mid + 1
    return F(low, scale)


def upper_log_two():
    # log 2 = 2 atanh(1/3). Bound the tail by a geometric series.
    t = F(1, 3)
    terms = 12
    partial = 2 * sum(t**(2*j + 1) / (2*j + 1) for j in range(terms))
    bound = partial + 2 * t**(2*terms + 1) / ((2*terms + 1) * (1 - t**2))
    check(F(1, 2) < partial < bound < F(7, 10), "log(2) enclosure")
    return bound


def deletion_row(R, A0, P, delta, z, d):
    m = 2**P
    sigma = F(1, R)
    b = 7 * sigma
    q = 1 - delta
    log2 = upper_log_two()
    logm = P * log2
    rough_log = P * F(7, 10)
    check(F(1, 2) < q < 1 and 0 < z <= 2 * (1 + b) * delta, "thinning hypotheses")
    check(3240000 * R < 1024**3 and (2 * rough_log)**4 < 4096**3,
          "published coarse count factors")
    cover_log = (2 * upper_root(3240000 * R * (2 * logm)**4 / m, 3) + 2 * logm / m
                 + 32 * A0 * upper_root(F(1, m), 8) * (1 + (F(P, 8) - 5) * log2))
    interval_error = 52 * upper_root(F(1, m), 8)
    if P == 240:
        # The original graph refinement and the outer bound on |U'|.
        units = upper_root(F(1, m), 4)
        record = 64 * units
        graph_log = 96 * units * logm
        rough_graph = 96 * rough_log / 2**(P//4)
        corners = [(1 + interval_error, 1 + b)]
    else:
        check(P >= 256 and 1 + b < 2, "Theorem 5 threshold and width")
        units = upper_root(F(1, m**5), 32)
        record = 64 * units
        graph_log = 24 * units * (1 + 5 * logm / 16)
        rough_graph = F(24, 2**(5*P//32)) * (1 + 5 * rough_log / 16)
        lam0, cross = F(4, 10**6), b / 96
        check(lam0 < cross < F(1, 100), "crossover outside the range of Theorem 5")
        # Endpoints of the affine pieces for (alpha/m, |U'|/m).
        corners = [(1 + interval_error, 1 + 96 * lam0),
                   (1 - lam0, 1 + 96 * lam0), (1 - cross, 1 + b)]
    mean = record + max(q*q*x + q*delta*y for x, y in corners)
    rough_count = (F(2 * 1024 * 4096, 2**(P//3)) + 5 * rough_log / m + rough_graph
                   + F(32 * A0, 2**(P//8)) * (1 + (F(P, 8) - 5) * F(7, 10)))
    check(rough_count < z*z / (4 * (1 + b) * delta), "published coarse union bound")
    slack = (1 - sigma - mean - z,
             z*z / (4 * (1 + b) * delta) - (cover_log + graph_log + 3 * logm / m),
             q * F(d-1, d)**2 - (1 - sigma)**2)
    check(min(slack) > 0, (R, P, "deletion", slack))
    # These decimal lower bounds are rounded down, including the strictest one.
    print(f"R={R}, N>=2^{2*P}, d={d}, lower slack numerators /10^15 = "
          + ", ".join(str(floor(v * 10**15)) for v in slack))


def check_constants():
    check_kernel()
    check_rounding()
    cases = {32: [(240, "0.040490", "0.000739", 91),
                  (256, "0.037380", "0.000369", 80),
                  (360, "0.036925", "0.000006", 78)],
             100: [(256, "0.010120", "0.000115", 202),
                   (360, "0.010008", "0.0000025", 200)]}
    for R, rows in cases.items():
        A0 = 5 if R == 32 else 2
        check_incidence(R, A0)
        for P, delta, z, d in rows:
            deletion_row(R, A0, P, F(delta), F(z), d)
    target, b = F(31, 32), F(7, 32)
    # 3072 (target - H*) at retention q has coefficients in descending order.
    coefficients = (3072 * (b + b/96), -3072 * (1 + b), 3072 * target)
    check(coefficients == (679, -3744, 2976), "limiting polynomial")
    a, b1, c = coefficients
    lo, hi = F("0.96308683"), F("0.96308684")
    check(2*a + b1 < 0 and (a*lo + b1)*lo + c > 0 > (a*hi + b1)*hi + c,
          "limiting root")
    check(hi + 96 * (1-lo) * F(4, 10**6) < target, "upper endpoint for the mean")
    check(F("0.98714054")**2 * hi < target**2 < F("0.98714056")**2 * lo,
          "limiting coefficient")
    print("0.96308683 < q* < 0.96308684, 0.98714054 < (31/32)/sqrt(q*) < 0.98714056")


def check_grid(R, first, last):
    blocks = 0
    weakest = None
    for i in range(first, last + 1):
        count, excess = Center(R, i).certify()
        blocks += count
        if weakest is None or excess < weakest[0]:
            weakest = excess, i
        if (i - first + 1) % 100 == 0:
            print(f"R={R} through center {i}, {blocks} blocks", flush=True)
    excess, i = weakest
    print(f"R={R}, centers {first}..{last}, {blocks} blocks, {last-first+1} neutral rows, "
          f"least excess above R+0.015 is {excess} at {i}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row", type=int, choices=(32, 100))
    parser.add_argument("--centers", type=int, nargs=2, metavar=("FIRST", "LAST"))
    parser.add_argument("--constants-only", action="store_true")
    args = parser.parse_args()
    check_constants()
    check_primal()
    if not args.constants_only:
        for row in ([args.row] if args.row else (32, 100)):
            start, end = args.centers or (0, row * Q // 2)
            if not 0 <= start <= end <= row * Q // 2:
                parser.error("centers must lie in the closed half interval")
            check_grid(row, start, end)
