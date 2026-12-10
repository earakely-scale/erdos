#!/usr/bin/env python3
"""Independent integer certificate for the four-fifths split of Erdős #530.

The kernel and transfer table come from upper-slope2/NOTES.md, §§2–3.
VERIFY.md proves the common-domain comparison and the extension past length 1536.
"""

import argparse
from fractions import Fraction as F
from math import floor, isqrt
from multiprocessing import Pool

import numpy as np


D = 240
CAP = 768
K = 192
DEPTH = 135
U = 2**17
TENTS = ((42, 54), (108, 99), (132, 89), (156, 332), (192, 163))
RADII = (0, 42, 78, 108, 132, 156, 192)
TABLE = (
    (2477, 2477, 1310, 1159, 591, 591, 245, 0),
    (3111, 848, 848, 357, 196, 94, 94, 0),
    (2015, 348, 185, 185, 185, 0, 0, 0),
    (1103, 614, 176, 176, 176, 109, 0, 0),
    (569, 569, 569, 563, 337, 140, 0, 0),
    (152, 152, 152, 152, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 0, 0, 0),
)
SPLIT_GAIN = F(2721, 10000)
# The extra gain suffices to test the strict five-place decimal in the task title.
AUDIT_GAIN = SPLIT_GAIN + F(1, 5_000_000)
EARLIER_GAIN = F(2716, 10000)
INT = np.int64


def integer_tables():
    """Return floors of UdK/2 and exact transfers in units of 1/4096."""
    assert 287 + sum(w for k, w in TENTS) == 1024
    heights = []
    transfer = []
    for r in range(K):
        broad = sum(F(w * max(k - r, 0), 1024 * k**2) for k, w in TENTS)
        height = D * (broad + (F(287, 1024) if r == 0 else 0))
        heights.append(int(height * U / 2))
        stop = int(4096 * D * broad)
        i = next(i for i in range(len(RADII) - 1) if r < RADII[i + 1])
        width = RADII[i + 1] - RADII[i]
        left = RADII[i + 1] - r
        right = r - RADII[i]
        row = []
        for t in range(DEPTH + 1):
            j = min(6, 7 * t // DEPTH)
            v = 7 * t - j * DEPTH
            lower = left * TABLE[i][j] + right * TABLE[i + 1][j]
            upper = left * TABLE[i][j + 1] + right * TABLE[i + 1][j + 1]
            num = (DEPTH - v) * lower + v * upper
            den = DEPTH * width
            row.append(min(stop, (2 * num + den) // (2 * den)))
        assert row[-1] == 0 and all(x >= y >= 0 for x, y in zip(row, row[1:]))
        transfer.append(row)
    return np.array(heights, dtype=INT), np.array(transfer, dtype=INT)


HEIGHT, TRANSFER = integer_tables()


def potential(c):
    """Sum the five floors of (T C)_j, using zero-extended length-k windows."""
    size = len(c)
    sums = np.zeros(size + 2 * K + 1, dtype=INT)
    sums[K + 1:K + 1 + size] = c
    np.cumsum(sums, out=sums)
    np.cumsum(sums, out=sums)
    center = 2 * sums[K:K + size]
    result = np.zeros(size, dtype=INT)
    for k, weight in TENTS:
        tent = sums[K + k:K + k + size] + sums[K - k:K - k + size] - center
        result += tent * weight // (1024 * k * k)
    return result


class SourceBox:
    """Embed all intervals [-a,b] in [-amax,bmax], with a common energy budget."""

    def __init__(self, amin, amax, bmin, bmax, nmin, gain):
        self.nmin = nmin
        self.nmax = amax + bmax
        self.amax = amax
        self.offset = np.arange(-min(amax, K - 1), min(bmax, K - 1) + 1, dtype=INT)
        self.active = slice(amax + int(self.offset[0]), amax + int(self.offset[-1]) + 1)
        self.radius = np.abs(self.offset)
        self.half_height = HEIGHT[self.radius]
        self.source = TRANSFER[self.radius, min(amax, DEPTH)]
        self.cut_slices = []
        for pos, capped in ((amax - CAP // 2, amin == CAP), (amax + CAP // 2, bmin == CAP)):
            if capped:
                self.cut_slices.append(slice(pos - K, pos + K + 1))
        self.budget = int(287 * U**2 * (nmin - D * gain))

    def rows(self, blocks):
        """Upper bounds for U(1-L/2), for each signed image-depth interval."""
        lo, hi, direction = np.array(blocks, dtype=INT).T[:, :, None]
        first = lo + direction * self.offset
        last = hi + direction * self.offset
        depth = np.clip(np.minimum(first, self.nmin - last), 0, DEPTH)
        opponent = TRANSFER[self.radius, depth]
        half_weight = self.half_height + (U // 8192) * (self.source - opponent)
        outside = (last < 0) | (first > self.nmax)
        return U - np.where(outside, 2 * self.half_height, half_weight)

    def trial(self, row, rounds):
        """Projected Richardson steps choose charges. Only the final cost certifies."""
        b = np.full(self.nmax + 1, U, dtype=INT)
        b[self.active] = row
        c = np.full(len(b), U, dtype=INT)
        for _ in range(rounds):
            p = potential(c)
            error = b - p - (287 * c // 1024)
            c = np.clip(c + (3 * error // 2), 0, 4 * U)
            for band in self.cut_slices:
                c[band] = U
        return c

    def costs(self, c, rows):
        """287 U² times an upper bound on each dual cost in (6)."""
        for band in self.cut_slices:
            assert len(c[band]) == 2*K + 1 and np.all(c[band] == U)
        p = potential(c)
        base = 287 * int(c @ (p + 5))
        residual = np.maximum(0, U - p)
        residual[self.active] = 0
        base += 1024 * int(residual @ residual)
        active = np.maximum(0, rows - p[self.active])
        return base + 1024 * np.sum(active * active, axis=1, dtype=INT)

    def prove(self, refine_images):
        depth = min(K + DEPTH, self.nmax // 2)
        width = 16
        blocks = [(u, min(u + width - 1, depth), sign)
                  for sign in (-1, 1) for u in range(0, depth + 1, width)]
        while blocks:
            rows = self.rows(blocks)
            # One charge vector often proves many disjoint blocks at once.
            c = self.trial(rows.max(axis=0), 8)
            costs = self.costs(c, rows)
            while int(costs.max()) > self.budget:
                worst = int(costs.argmax())
                c = self.trial(rows[worst], 16)
                costs = np.minimum(costs, self.costs(c, rows))
                if costs[worst] > self.budget:
                    if not refine_images:
                        return False
                    lo, hi, sign = blocks[worst]
                    if lo == hi:
                        raise ArithmeticError(
                            f"uncertified arms {self.amax},{self.nmax-self.amax}, "
                            f"image depth {lo}, sign {sign}, cost excess "
                            f"{int(costs[worst]) - self.budget}")
                    break
            else:
                return True
            pending = []
            for block, cost in zip(blocks, costs):
                if cost <= self.budget:
                    continue
                lo, hi, sign = block
                mid = (lo + hi) // 2
                pending.append((lo, mid, sign))
                if mid < hi:
                    pending.append((mid + 1, hi, sign))
            blocks = pending
        return True


def test_box(amin, amax, bmin, bmax, low, high, gain):
    """Return the number of certified reflected arm pairs, splitting as necessary."""
    if amin > bmax or amin + bmin > high or amax + bmax < low:
        return 0
    # Intersect with a <= b and low <= a+b <= high before forming the larger grid.
    amax = min(amax, bmax, high - bmin)
    bmin = max(bmin, amin, low - amax)
    amin = max(amin, low - bmax)
    bmax = min(bmax, high - amin)
    if amin > amax or bmin > bmax:
        return 0
    smallest = max(low, amin + bmin)
    single = amin == amax and bmin == bmax
    box = SourceBox(amin, amax, bmin, bmax, smallest, gain)
    if box.prove(single):
        return sum(max(0, min(bmax, high - a) - max(bmin, a, low - a) + 1)
                   for a in range(amin, amax + 1))
    if amax - amin >= bmax - bmin:
        mid = (amin + amax) // 2
        left = (amin, mid, bmin, bmax)
        right = (mid + 1, amax, bmin, bmax)
    else:
        mid = (bmin + bmax) // 2
        left = (amin, amax, bmin, mid)
        right = (amin, amax, mid + 1, bmax)
    return test_box(*left, low, high, gain) + test_box(*right, low, high, gain)


def arm_jobs(low, high):
    # A cap is its own bin: every witness for that arm must carry the unit band.
    stride = 12
    bins = [(start, min(CAP - 1, start + stride - 1)) for start in range(0, CAP, stride)]
    bins.append((CAP, CAP))
    return [(a, aa, b, bb, low, high, AUDIT_GAIN if low >= 300 else EARLIER_GAIN)
            for a, aa in bins for b, bb in bins
            if a <= bb and a + b <= high and aa + bb >= low]


def prove_job(job):
    return test_box(*job)


def local_weight(n, center, image, offset, sign=1):
    """Evaluate (3) directly with rational arithmetic, including the singleton case."""
    r = abs(offset)
    if r >= K:
        return F(0)
    kernel = F(287 * (r == 0), 1024)
    for k, w in TENTS:
        kernel += F(w * max(0, k-r), 1024*k*k)
    site = image + sign * offset
    if not 0 <= site <= n:
        return 2 * D * kernel
    own = int(TRANSFER[r, min(center, n-center, DEPTH)])
    partner = int(TRANSFER[r, min(site, n-site, DEPTH)])
    return D * kernel + F(own-partner, 4096)


def check_integer_model():
    nodes = 2*CAP + 1
    max_charge = 4*U
    bound = 2**63
    assert 4 * (nodes+2*K+1)**2 * max_charge < bound  # second differences
    assert max(w*k*k for k, w in TENTS) * max_charge < bound
    assert nodes * (287*max_charge*(max_charge+5) + 1024*U**2) < bound

    for size in (1, 42, 193, nodes):
        c = (104729 * np.arange(1, size+1, dtype=INT)) % (max_charge+1)
        p = potential(c)
        for j in {0, size//2, size-1}:
            direct = 0
            for k, w in TENTS:
                total = sum((k-abs(j-h))*int(c[h])
                            for h in range(max(0, j-k+1), min(size, j+k)))
                direct += w * total // (1024*k*k)
            assert direct == p[j]

    box = SourceBox(16, 21, 278, 286, 300, AUDIT_GAIN)
    for direction in (-1, 1):
        for lo, hi in ((0, 15), (135, 150)):
            upper = box.rows([(lo, hi, direction)])[0]
            for n, a in ((300, 16), (307, 21)):
                for u in (lo, (lo+hi)//2, hi):
                    for o, b in zip(box.offset, upper):
                        if -a <= o <= n-a:
                            weight = local_weight(n, a, u, int(o), direction)
                            assert int(b) >= U * (1 - weight/2)

    # A finer primal vector on the original grid separates the two minimum lengths.
    n, a = 288, 19
    scale = 2**22
    weights = [local_weight(n, a, a, j-a) for j in range(n+1)]
    b = np.array([floor(scale * (1 - w/2)) for w in weights], dtype=INT)
    c = np.full(n+1, scale, dtype=INT)
    for _ in range(48):
        error = b - potential(c) - 287*c//1024
        c = np.clip(c + 3*error//2, 0, 4*scale)
    energy = F(287*sum(int(x)**2 for x in c), 1024)
    for k, w in TENTS:
        windows = np.convolve(c, np.ones(k, dtype=INT))
        energy += F(w*sum(int(x)**2 for x in windows), 1024*k*k)
    linear = sum((w - 2) * int(x) for w, x in zip(weights, c))
    ceiling = (n + energy/scale**2 + linear/scale) / D
    assert EARLIER_GAIN < ceiling < F(".271871019") < SPLIT_GAIN
    print(f"n=288, center 19, identity map: primal gain ceiling {ceiling}")


def root_upper(x, degree):
    """Outward dyadic bound for a nonnegative square or cube root."""
    unit = 1 << 160
    target = -(-(x.numerator * unit**degree) // x.denominator)
    if degree == 2:
        lower = isqrt(target)
    elif degree == 3:
        lower, end = 0, 1 << ((target.bit_length() + 2) // 3)
        while end - lower > 1:
            mid = (lower + end) // 2
            if mid**3 <= target:
                lower = mid
            else:
                end = mid
        if end**3 == target:
            lower = end
    else:
        raise ValueError(degree)
    result = F(lower + (lower**degree < target), unit)
    assert result**degree >= x
    return result


def unit_log_upper(x):
    """Bound log(x) for 1 <= x <= 2 with the atanh series and a geometric tail."""
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    terms = 12
    return 2 * (sum(t**(2*j + 1) / (2*j + 1) for j in range(terms))
                + t**(2*terms + 1) / ((2*terms + 1) * (1 - t*t)))


LOG_TWO = unit_log_upper(F(2))


def log_upper(x):
    assert x >= 1
    power = (x.numerator // x.denominator).bit_length() - 1
    return power * LOG_TWO + unit_log_upper(x / 2**power)


def check_slope(beta, split, xi):
    rho = F(1, 2 * D)
    loss = rho**2 * split
    delta = (beta - loss) / 2
    q = 1 - delta

    def margin(z, b):
        return z*z + b * (2*z - F(5, 2) * (1 + xi - z)) - (2 + xi*xi)

    assert 0 < delta < 1 and delta**2 - F(9, 2)*delta < 0
    assert 2*q - F(5, 2)*(1 + xi - q) > 0
    assert margin(F(43, 50), 1) > 0
    endpoints = (margin(1 - delta * split, split), margin(q, 1))
    assert min(endpoints) > 0
    places = 10**12
    digit = isqrt(q.numerator * places**2 // q.denominator)
    assert F(digit, places)**2 < q < F(digit + 1, places)**2
    print(f"gain {beta}: loss {loss}, s* <= {1/delta}, q = {q}, "
          f"{digit}/{places} < sqrt(q) < {digit+1}/{places}")
    print(f"  counting margins at b={split},1: {endpoints[0]}, {endpoints[1]}")
    return delta, endpoints


# b, L1, L, eta, gamma, c; decimal upper bounds for width and the two log ratios.
FINITE_ROWS = (
    (107, 17 << 24, 1 << 17, ".00107", ".0094", ".94", ".982", ".978", ".980"),
    (116, 17 << 27, 31 << 14, ".00071", ".0047", ".935", ".981", ".897", ".898"),
    (136, 27 << 33, 17 << 19, ".000213", ".001065", ".931", ".982", ".969", ".970"),
    (166, 27 << 43, 9 << 26, ".0000298", ".000141", ".93", ".984", ".964", ".966"),
    (172, 27 << 45, 1 << 30, ".000012", ".0001", ".9299", ".965", ".918", ".920"),
    (180, 17 << 48, 1 << 32, ".0000125", ".000057", ".92985", ".927", ".918", ".919"),
    (204, 17 << 56, 1 << 37, ".00000312", ".000013", ".9298", ".928", ".661", ".662"),
)
EXTRA_ROWS = (
    (180, 17 << 48, 1 << 32, ".0000125", ".000057", ".9297", ".927", "", ".919"),
    (204, 17 << 56, 1 << 37, ".00000312", ".000013", ".92965", ".928", "", ".662"),
    (220, 17 << 60, 1 << 40, ".0000008", ".000005", ".92964", ".905", "", ".510"),
)


def finite_row(row, delta, log_bound):
    exponent, level1, level, *decimals = row
    eta, gamma, factor, width_bound = map(F, decimals[:4])
    q = 1 - delta
    m = 2**exponent
    inv_m = F(1, m)
    inv_sqrt_m = root_upper(inv_m, 2)
    log_m = exponent * LOG_TWO
    A, C, xi, rho = F(19, 10), F(33, 32), F(1, 128), F(1, 2 * D)
    kappa = q + gamma
    assert m >= 4096 and kappa + inv_m <= F(9, 10)
    assert (q - F(1, 1024))**2 > (F(17, 16) - q*q/2 + F(1, 4096)) * F(129, 120)
    p = root_upper(49152 * log_m * inv_m, 3)
    assert p <= 1

    f1 = F(12 * 193, level1)
    error1 = (32 * C*C/3 * inv_sqrt_m + 2*C*level1*(601*inv_m + 6*inv_sqrt_m)
              + 96*18*root_upper(level1*inv_m, 2) + (400*level1**3 + 1)*inv_m)
    assert level1**2 <= 2*m and kappa - f1 >= F(43, 50) and error1 < xi*xi

    def record(l):
        d = A - l
        e = 3*d + l/2
        z = 24*d + 8*l/3 + (2 + F(2, level))*e
        return (d + e/8 + z/1024) / level

    f = record(F(17, 20))
    assert record(F(0)) < F(3, level) and kappa - F(3, level) >= F(17, 20)
    assert level >= 1024 and 1024*level**2 <= A*m and 39*A**3 < 17**2
    omega = A * (1 + 8192*level**3) * inv_m
    assert 0 < eta <= F(1, 32) and omega <= eta**2/4 and kappa-f >= q+eta
    assert 1 + eta/2 <= C
    radius = 2*delta/eta + rho
    assert 1 <= radius and 128*radius <= m and 1 + rho + F(1, 128) < C
    j = 32*level**2 + 8*level
    assert F(16, 15)*C*j <= 36*level**2
    u0 = (1024*C*C*j/(6*level) + 24*C*level**2) * inv_sqrt_m
    u1 = 2*C*level*(1+300*j)*inv_m
    u2 = 96*17*root_upper(level*inv_m, 2) + (208*1024*A*level**3 + C)*inv_m
    assert u0 + u1 + u2 < xi**2
    peak = D * (F(287, 1024) + sum(F(w, 1024*k) for k, w in TENTS))
    width = peak*(u0*root_upper(F(5, 6), 2) + u1 + u2*radius) / (2*(1-rho)*eta)

    z = kappa - f - q*(1+eta)
    assert z > 0 and kappa**2 <= factor**2*q
    tail = z*z / (2*q*delta*(1+eta))
    entropy = ((2*p+inv_m)*2*log_m + f1*(1+log_upper(F(level1, 12)))
               + f*(1+log_upper(A/f)) + (2*log_m+LOG_TWO)*inv_m)
    assert width < width_bound < 1, (exponent, factor, "width")
    assert entropy/tail < F(log_bound) < 1, (exponent, factor, "log count")


def arithmetic():
    grid, _ = check_slope(F(271, 1000), F(5, 6), F(1, 128))
    floor, _ = check_slope(EARLIER_GAIN, F(5, 6), F(1, 128))
    split, margins = check_slope(SPLIT_GAIN, F(4, 5), F(1, 1024))
    finer, _ = check_slope(AUDIT_GAIN, F(4, 5), F(1, 1024))
    assert 1/grid == F(13824000, 1873127) < F("7.38018")
    assert 0 < 1/grid - F(2000, 271) < F(1, 10000)
    assert 1/floor == F(69120000, 9386371) < F("7.3639")
    assert 1/split == F(2880000, 391819) < F("7.35034")
    assert 1-grid < F(".92978590")**2 and 1-floor < F(".92962456")**2
    assert 1-split == F(2488181, 2880000) < F(".92949005")**2
    assert 1-split - F(".92949")**2 == F(6841, 90_000_000_000)
    assert F(".92949")**2 - (1-finer) == F(2159, 90_000_000_000)
    assert margins == (F(328078665079, 829440000000000), F(4371250154419, 33177600000000))
    for row in FINITE_ROWS:
        finite_row(row, grid, row[-2])
    for row in FINITE_ROWS + EXTRA_ROWS:
        finite_row(row, floor, row[-1])
    print("finite rows: all 7 slope3 and 10 slope-floor rows pass")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lengths", type=int, nargs=2, default=(288, 1536),
                        metavar=("FIRST", "LAST"))
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--arithmetic-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with Python assertions enabled")
    low, high = args.lengths
    if not (288 <= low <= high <= 1536 and args.workers >= 1):
        parser.error("require 288 <= FIRST <= LAST <= 1536 and positive workers")
    check_integer_model()
    arithmetic()
    if args.arithmetic_only:
        return
    for first, last in ((low, min(high, 299)), (max(low, 300), high)):
        if first > last:
            continue
        jobs = arm_jobs(first, last)
        with Pool(args.workers) as pool:
            count = 0
            for index, result in enumerate(pool.imap(prove_job, jobs), 1):
                count += result
                if index % 256 == 0:
                    print(f"  {index}/{len(jobs)} boxes, {count} pairs", flush=True)
        counts = [(n, n // 2 - max(0, n - CAP) + 1) for n in range(first, last + 1)]
        assert count == sum(pairs for n, pairs in counts)
        shifts = sum(pairs * min(n + 1, 2 * (K + DEPTH) + 1) for n, pairs in counts)
        capped = sum(n >= CAP for n, pairs in counts)
        gain = SPLIT_GAIN if first >= 300 else EARLIER_GAIN
        print(f"lengths {first}..{last}: {count:,} reflected pairs, {shifts:,} image cases, "
              f"{capped} extensible pairs; gain >= {gain}", flush=True)
        if first >= 300:
            print(f"  same witnesses pass the stronger gain {AUDIT_GAIN}", flush=True)


if __name__ == "__main__":
    main()
