"""Replay the 74/75 grid certificate using the standard library and exact integers."""

import argparse
import json
from bisect import bisect_right
from fractions import Fraction
from itertools import accumulate
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
TABLE = HERE.parent / "upper-smaller-k3" / "allocations-32.json"
N = 512
RANGE = 111                     # w_t > 0 exactly for |t| <= 111
HEIGHT = 16384
BAND_STARTS = (0, 12, 24, 40, 56, 80)
MASS_NUM, MASS_DEN = 3099999, 100000
MASS_UNIT = 4096
POT_UNIT = 65536
KERNEL_DEN = 1600 * lcm(*(h*h for h in range(1, 8)))
COEFS = [c * (KERNEL_DEN // (1600*h*h))
         for h, c in enumerate((4, 2, 7, 10, 5, 37, 10), 1)]
BOUND_DEN = 4 * MASS_DEN * POT_UNIT**2
TARGET = Fraction(16001, 500)
# Inclusive offsets grouped by the band read from the allocation table.
BANDS = []
for k, start in enumerate(BAND_STARTS):
    end = BAND_STARTS[k+1]-1 if k+1 < len(BAND_STARTS) else RANGE
    BANDS.extend([(2*k, -end, -start), (2*k+1, max(1, start), end)])


def require(condition, message):
    if not condition:
        raise ValueError(message)


def kernel_num(t):
    return (4 * KERNEL_DEN if t == 0 else 0) + sum(
        a * max(0, 16*h - abs(t)) for h, a in enumerate(COEFS, 1))


KERNEL = [kernel_num(t) for t in range(-RANGE, RANGE+1)]


def band_index(offset):
    return 2*(bisect_right(BAND_STARTS, abs(offset))-1) + (offset > 0)


def decode(knots, ordinates):
    require(len(ordinates) == len(knots)
            and all(type(y) is int and 0 <= y <= HEIGHT for y in ordinates),
            "invalid height ordinates")
    result = []
    for left, right, u, v in zip(knots, knots[1:], ordinates, ordinates[1:]):
        width = right - left
        result.extend(((width-t)*u + t*v) // width for t in range(width))
    return result + [ordinates[-1]]


class Profile:
    """One signed band's exact integer ordinates and its translated interval maxima."""

    def __init__(self, values):
        self.values = values
        self.prefix = list(accumulate(values, max))
        self.suffix = list(accumulate(reversed(values), max))[::-1]
        self.powers = [values]
        self.windows = {}

    def window(self, width):
        """At index RANGE+x, max over x..x+width with constant endpoint extension."""
        if width in self.windows:
            return self.windows[width]
        vals = self.values
        last = len(vals) - 1
        # A negative starting coordinate queries a prefix of the profile.
        left = [self.prefix[min(last, max(0, x+width))] for x in range(-RANGE, 0)]
        if width < len(vals):
            k = (width+1).bit_length()-1
            while len(self.powers) <= k:
                shift = 1 << (len(self.powers)-1)
                p = self.powers[-1]
                self.powers.append(list(map(max, p, p[shift:])))
            p = self.powers[k]
            shift = width+1 - (1 << k)
            middle = list(map(max, p, p[shift:])) if shift else p
        else:
            middle = []
        result = left + middle + self.suffix[len(middle):] + [vals[-1]]*(N+RANGE-last)
        self.windows[width] = result
        return result

    def minimum(self, lo, hi):
        last = len(self.values) - 1
        return min(self.values[min(lo, last):min(hi, last)+1])


class AllocationRow:
    def __init__(self, entry):
        self.lo, self.hi = entry["lo"], entry["hi"]
        require(type(self.lo) is int and type(self.hi) is int and 0 <= self.lo <= self.hi <= N,
                "invalid overlap interval")
        self.radius = entry.get("rad")
        rows = entry["heights"]
        require(len(rows) == 12, "expected 12 signed bands")
        self.right = []
        if self.radius is None:
            knots = entry["knots"]
            require(knots[0] == 0 and knots[-1] == self.hi
                    and all(type(x) is int for x in knots)
                    and all(a < b for a, b in zip(knots, knots[1:])), "invalid knots")
            self.left = [Profile(decode(knots, row)) for row in rows]
        else:
            r = self.radius
            require(type(r) is int and r > 0 and r % 8 == 0 and 2*r <= self.lo,
                    "invalid radius")
            knots = list(range(0, r+1, 8))
            count = r // 8
            require(all(len(row) == 2*count+1 for row in rows), "invalid radius row")
            self.left = [Profile(decode(knots, row[:count] + [row[-1]])) for row in rows]
            self.right = [Profile(decode(knots, row[count:])) for row in rows]

    def height(self, overlap, pos, offset):
        """The exact numerator of P_l(pos,offset), for 0 <= pos <= overlap."""
        band = band_index(offset)
        r = self.radius
        if r is None or pos < r:
            return self.left[band].values[pos]
        if overlap-pos < r:
            return self.right[band].values[overlap-pos]
        return self.left[band].values[-1]

    def share_num(self, overlap, i, j):
        """2*HEIGHT times the unaveraged share in overlap-end numbering."""
        if j > overlap:
            return 2*HEIGHT
        t = j-i
        return HEIGHT + self.height(overlap, i, t) - self.height(overlap, overlap-j, t)

    def own_minimum(self, band, a, b, c, d):
        left = self.left[band]
        r = self.radius
        if r is None:
            return left.minimum(a, b)
        candidates = []
        if a < r:
            candidates.append(left.minimum(a, b))
        if c < r:
            candidates.append(self.right[band].minimum(c, d))
        if b >= r and d >= r:
            candidates.append(left.values[-1])
        return min(candidates)

    def coefficient_bounds(self, a, b, c, d, low, high):
        """Yield (offset, lower numerator of the share) throughout a rectangle."""
        r = self.radius
        for band, first, last in BANDS:
            first, last = max(first, low), min(last, high)
            if first > last:
                continue
            own = HEIGHT + self.own_minimum(band, a, b, c, d)
            left = self.left[band].window(d-c)
            if r is not None:
                right = self.right[band].window(b-a)
                common = self.left[band].values[-1]
            for t in range(first, min(last, d)+1):
                partner = left[RANGE+c-t]
                if r is not None:
                    right_max = right[RANGE+a+t]
                    if c-t >= r:
                        partner = right_max
                    elif a+t < r:
                        partner = max(partner, right_max)
                    if d-t >= r and b+t >= r:
                        partner = max(partner, common)
                yield t, own-partner
            for t in range(max(first, d+1), last+1):
                yield t, 2*HEIGHT


def prepare(record):
    level, bins = record
    require(type(level) is int and 0 < level < 2*POT_UNIT, "invalid positive level")
    require(len(bins) == 65 and all(type(x) is int and 0 <= x <= MASS_UNIT for x in bins),
            "invalid binned masses")
    mass = [x for x in bins[:-1] for _ in range(8)] + [bins[-1]]
    # F(q) = sum_j (q-j)_+ mass[j]. A length-h tent is its second difference.
    prefix = [0] + list(accumulate(accumulate([0]*112 + mass + [0]*112)))
    mid = prefix[112:112+N+1]
    broad = [0]*(N+1)
    for h, coef in enumerate(COEFS, 1):
        width = 16*h
        broad = [v + coef*(l+r-2*m) for v, l, r, m in
                 zip(broad, prefix[112-width:], prefix[112+width:], mid)]
    scale = POT_UNIT // MASS_UNIT
    x = [max(0, level - scale*y // KERNEL_DEN) for y in broad]
    norm = sum(v*y for v, y in zip(mass, broad))
    cost = (4*scale**2 * norm + KERNEL_DEN-1) // KERNEL_DEN
    base = 8*MASS_NUM*POT_UNIT*level - MASS_DEN*(cost + sum(v*v for v in x))
    return base, x


def replay(data, entries):
    rows = data["rows"]
    require(len(entries) == len(rows) > 0, "one block list required per table entry")
    witnesses = [prepare(record) for record in data["witnesses"]]
    masks = [0]*(N+1)
    full_forward = full_reverse = 0
    local_cache = {}
    next_lo = 0
    least = None
    cells = 0
    for rid, (entry, blocks) in enumerate(zip(entries, rows)):
        row = AllocationRow(entry)
        require(row.lo == next_lo, "allocation rows must partition 0..512")
        next_lo = row.hi+1
        for bid, block in enumerate(blocks):
            a, b, c, d, wid = block
            require(all(type(v) is int for v in block)
                    and 0 <= a <= b <= N and 0 <= c <= d <= N
                    and 0 <= wid < len(witnesses), "malformed rectangle or witness index")
            count = 0
            for i in range(a, b+1):
                lo, hi = max(row.lo, i+c), min(row.hi, i+d)
                if lo <= hi:
                    mask = ((1 << (hi-lo+1))-1) << lo
                    require(not (masks[i] & mask), "overlapping rectangles")
                    masks[i] |= mask
                    count += hi-lo+1
                    if hi == N:
                        full_forward |= 1 << i
                        full_reverse |= 1 << (N-i)
            require(count > 0, "empty rectangle")
            base, x = witnesses[wid]
            low, high = max(-RANGE, -a), min(RANGE, N-b)
            key = wid, a, b
            if key not in local_cache:
                local_cache[key] = ([x[a+t] for t in range(low, high+1)] if a == b else
                                    [min(x[a+t:b+t+1]) for t in range(low, high+1)])
            local = local_cache[key]
            saved = 0
            for t, coeff in row.coefficient_bounds(a, b, c, d, low, high):
                z = 2*6997*KERNEL[RANGE+t]*coeff // (1000*KERNEL_DEN)
                y = local[t-low]
                residual = max(0, y-z)
                saved += y*y-residual*residual
            num = base + MASS_DEN*saved
            where = (rid, bid, a, b, c, d, wid)
            require(num * TARGET.denominator > BOUND_DEN * TARGET.numerator,
                    f"insufficient bound in row {rid}, block {bid}, witness {wid}")
            if least is None or num < least[0]:
                least = num, where
            cells += 1
    require(next_lo == N+1, "incomplete allocation table")
    for i, mask in enumerate(masks):
        require(mask == ((1 << (N+1-i))-1) << i, f"incomplete coverage at center {i}")
    all_centers = (1 << (N+1))-1
    require(full_forward == full_reverse == all_centers, "missing full-overlap numbering")
    return (Fraction(least[0], BOUND_DEN), least[1], len(witnesses), cells,
            sum(m.bit_count() for m in masks), full_reverse.bit_count())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=HERE / "row.json")
    parser.add_argument("--table", type=Path, default=TABLE)
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text(encoding="ascii"))
    entries = json.loads(args.table.read_text(encoding="ascii"))
    bound, where, witnesses, cells, pairs, extra = replay(data, entries)
    print(f"{witnesses} witnesses, {cells} blocks, {pairs} pairs (i,l)")
    print(f"{extra} additional reflected placements at l = {N}; both numberings covered")
    print(f"least certified value {bound} ({float(bound):.10f})")
    print(f"at (row, block, i_lo, i_hi, k_lo, k_hi, witness) = {where}")
    print(f"excess over 32.002 = {bound - TARGET}")


if __name__ == "__main__":
    main()
