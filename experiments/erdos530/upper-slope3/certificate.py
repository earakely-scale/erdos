"""Integer certificate for the discrete energy inequality in NOTES.md.

The kernel, transfer table and checking logic are those of ../upper-slope2/certificate.py.
The only change is STRIDE = 1: every length n >= 288 is certified, not only multiples of eight.
"""

import os
from fractions import Fraction
from itertools import pairwise
from multiprocessing import Pool

import numpy as np


MESH = 240
STRIDE = 1
MIN_LENGTH = 288
BETA = Fraction(271, 1000)

WEIGHT_UNIT = 1024
DIAGONAL = 287
WINDOWS = ((42, 54), (108, 99), (132, 89), (156, 332), (192, 163))
WIDTH = max(k for k, _ in WINDOWS)
CAP = 4 * WIDTH

PAY_UNIT = 4096
DEPTH = 135
KNOTS = (0, 42, 78, 108, 132, 156, 192)
AMOUNTS = np.array([
    [2477, 2477, 1310, 1159, 591, 591, 245, 0],
    [3111, 848, 848, 357, 196, 94, 94, 0],
    [2015, 348, 185, 185, 185, 0, 0, 0],
    [1103, 614, 176, 176, 176, 109, 0, 0],
    [569, 569, 569, 563, 337, 140, 0, 0],
    [152, 152, 152, 152, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
], dtype=np.int64)

CHARGE_UNIT = 2**16
BROAD_WEIGHT = WEIGHT_UNIT - DIAGONAL
TRIAL_WIDTH = 146


def broad_height(r):
    """The broad part of the physical kernel at mesh displacement r."""
    return sum(Fraction(MESH * weight * max(0, k-r), WEIGHT_UNIT * k*k)
               for k, weight in WINDOWS)


def make_tables():
    depths = np.arange(DEPTH + 1, dtype=np.int64)
    left, rem = np.divmod(depths * (AMOUNTS.shape[1] - 1), DEPTH)
    right = np.minimum(left + 1, AMOUNTS.shape[1] - 1)
    pay = np.zeros((WIDTH + 1, DEPTH + 1), dtype=np.int64)
    height = np.zeros(WIDTH + 1, dtype=np.int64)
    for row, (low, high) in enumerate(pairwise(KNOTS)):
        width = high - low
        for r in range(low, high + 1):
            a = ((high-r)*AMOUNTS[row] + (r-low)*AMOUNTS[row+1])
            cash = ((DEPTH-rem)*a[left] + rem*a[right] + DEPTH*width//2) // (DEPTH*width)
            broad = broad_height(r)
            pay[r] = cash.clip(0, (PAY_UNIT*broad).__floor__())
            full = broad + (Fraction(MESH*DIAGONAL, WEIGHT_UNIT) if r == 0 else 0)
            height[r] = (PAY_UNIT*full).__floor__()
    return pay, height


PAY, HEIGHT = make_tables()


def potential_floor(charges, trial=False):
    """Lower bound in charge units for the broad potential, or a trial approximation."""
    padded = np.pad(charges, ((0, 0), (WIDTH, WIDTH)))
    primitive = np.pad(padded.cumsum(axis=1).cumsum(axis=1), ((0, 0), (1, 0)))
    size = charges.shape[1]
    middle = primitive[:, WIDTH:WIDTH+size]
    windows = ((TRIAL_WIDTH, BROAD_WEIGHT),) if trial else WINDOWS
    total = np.zeros_like(charges)
    for k, weight in windows:
        overlap_sum = (primitive[:, WIDTH+k:WIDTH+k+size] - 2*middle
                       + primitive[:, WIDTH-k:WIDTH-k+size])
        total += weight*overlap_sum // (WEIGHT_UNIT*k*k)
    return total


def dual_upper(rhs, cuts):
    """Upper bound on the dual cost in units 1/(DIAGONAL * CHARGE_UNIT^2)."""
    charges = np.full_like(rhs, CHARGE_UNIT)
    for iteration in range(12):
        broad = potential_floor(charges, trial=iteration < 10)
        residual = rhs - broad - DIAGONAL*charges//WEIGHT_UNIT
        charges = np.maximum(0, charges + 3*residual//2)
        assert charges.max() <= 5*CHARGE_UNIT
    for cut in cuts:
        charges[:, cut-WIDTH:cut+WIDTH+1] = CHARGE_UNIT
    broad = potential_floor(charges)
    shortfall = np.maximum(0, rhs - broad)
    entries = DIAGONAL*charges*(broad + len(WINDOWS)) + WEIGHT_UNIT*shortfall**2
    return entries.sum(axis=1)


def check_centers(n, centers, cuts=()):
    """Prove all matched-center shifts for each requested source center."""
    if not centers:
        return 0, 0
    offsets = np.arange(1-WIDTH, WIDTH, dtype=np.int64)
    radii = abs(offsets)
    kernel = HEIGHT[radii]
    reach = WIDTH + DEPTH
    shifts = np.arange(n+1) if n <= 2*reach else np.r_[
        np.arange(reach+1), np.arange(n-reach+1, n+1)]
    target = shifts[:, None] + offsets
    depth = np.minimum(target, n-target)
    # -kernel gives full singleton weight after the cap at 2*kernel below.
    opponent = np.where(depth < 0, -kernel, PAY[radii, depth.clip(0, DEPTH)])
    envelopes = {}
    nodes = np.arange(n+1)
    cost_limit = ((n-MESH*BETA) * DIAGONAL*CHARGE_UNIT**2).__floor__()
    pending = [(i, 0, len(shifts)-1) for i in centers]
    witnesses = covered = 0
    while pending:
        children = []
        for start in range(0, len(pending), 80):
            batch = pending[start:start+80]
            for _, lo, hi in batch:
                if (lo, hi) not in envelopes:
                    envelopes[lo, hi] = opponent[lo:hi+1].max(axis=0)
            worst = np.stack([envelopes[lo, hi] for _, lo, hi in batch])
            source = np.array([i for i, _, _ in batch], dtype=np.int64)
            source_depth = np.minimum(np.minimum(source, n-source), DEPTH)
            local = np.minimum(2*kernel, kernel + PAY[radii, source_depth[:, None]] - worst)
            assert local.min() >= 0
            offsets_at_nodes = nodes - source[:, None]
            at_nodes = np.take_along_axis(local, (offsets_at_nodes+WIDTH-1).clip(0, 2*WIDTH-2),
                                          axis=1)
            rhs = CHARGE_UNIT - np.where(abs(offsets_at_nodes) < WIDTH,
                                          CHARGE_UNIT*at_nodes//(2*PAY_UNIT), 0)
            for cut in cuts:
                assert WIDTH <= cut <= n-WIDTH and np.all(abs(cut-source) >= 2*WIDTH)
            costs = dual_upper(rhs, cuts)
            for (i, lo, hi), cost in zip(batch, costs, strict=True):
                if cost <= cost_limit:
                    witnesses += 1
                    covered += hi-lo+1
                else:
                    assert lo < hi, (n, i, int(shifts[lo]), int(cost), cost_limit)
                    mid = (lo+hi)//2
                    children.extend(((i, lo, mid), (i, mid+1, hi)))
        pending = children
    assert covered == len(centers)*len(shifts)
    return witnesses, covered


def self_check():
    assert sum(weight for _, weight in WINDOWS) + DIAGONAL == WEIGHT_UNIT
    assert KNOTS[0] == 0 and KNOTS[-1] == WIDTH and MIN_LENGTH % STRIDE == 0
    assert CAP > 2*(WIDTH + DEPTH) and CAP//2 >= 2*WIDTH
    # Signed 64-bit bounds for interpolation, prefixes, tent sums, updates and costs.
    limit = 2**63
    size = 2*CAP + 1
    charge = 5*CHARGE_UNIT
    assert 2*DEPTH*WIDTH*int(AMOUNTS.max()) < limit
    assert 4*(size+2*WIDTH+1)**2*charge < limit
    assert WEIGHT_UNIT*WIDTH**2*charge < limit
    assert 10*MESH*CHARGE_UNIT*PAY_UNIT < limit
    assert 10*(MESH+WEIGHT_UNIT)*charge < limit
    assert size*(DIAGONAL*charge*(charge+len(WINDOWS)) + WEIGHT_UNIT*CHARGE_UNIT**2) < limit
    for r in range(WIDTH+1):
        assert PAY[r].min() >= 0 and PAY[r].max() <= PAY_UNIT*broad_height(r)
    # Compare both potential endpoints to literal rational matrix multiplication.
    row = ((17*np.arange(WIDTH+11, dtype=np.int64)+3) % 31) * (CHARGE_UNIT//29)
    lower = potential_floor(row[None, :])[0]
    for j in (0, 19, WIDTH//2, WIDTH+10):
        direct = sum((broad_height(abs(j-z))*int(v)/MESH for z, v in enumerate(row)),
                     Fraction(0))
        assert int(lower[j]) <= direct < int(lower[j])+len(WINDOWS)
    # Check the worst-opponent convention against individual translated rows.
    for i, z in ((0, 51), (37, 2), (80, 113)):
        r = abs(z-i)
        own = int(PAY[r, min(i, MIN_LENGTH-i, DEPTH)])
        for s in (0, 41, MIN_LENGTH):
            other = s + z-i
            if 0 <= other <= MIN_LENGTH:
                partner = int(PAY[r, min(other, MIN_LENGTH-other, DEPTH)])
                assert (HEIGHT[r] + own - partner) + (HEIGHT[r] + partner - own) == 2*HEIGHT[r]
            else:
                assert min(2*HEIGHT[r], 2*HEIGHT[r]+own) == 2*HEIGHT[r]


def check_length(n):
    """All certificate work at one length: (base pairs, witnesses, shifts, stretch)."""
    witnesses = shifts = base = stretch = 0
    first, last = max(0, n-CAP), n//2
    if n % STRIDE == 0:
        base += last-first+1
    if n >= CAP:
        cuts = [first+CAP//2]
        if first == CAP:
            cuts.append(first-CAP//2)
        count, pairs = check_centers(n, [first], cuts)
        witnesses += count
        shifts += pairs
        stretch += 1
        first += 1
    if n % STRIDE == 0:
        count, pairs = check_centers(n, range(first, last+1))
        witnesses += count
        shifts += pairs
    return base, witnesses, shifts, stretch


def check():
    self_check()
    lengths = list(range(MIN_LENGTH, 2*CAP+1))
    workers = int(os.environ.get("WORKERS", os.cpu_count() or 1))
    with Pool(workers) as pool:
        results = pool.map(check_length, lengths[::-1], chunksize=1)
    base, witnesses, shifts, stretch = (sum(col) for col in zip(*results))
    assert len(results) == len(lengths)
    assert base == sum(1 for left in range(CAP+1) for right in range(left, CAP+1)
                       if left+right >= MIN_LENGTH and (left+right) % STRIDE == 0)
    assert stretch == CAP+1
    print(f"{len(lengths):,} lengths, {base:,} reflected arm pairs at the certified radii, "
          f"{stretch:,} extensible centers")
    print(f"{shifts:,} center/shift cases, {witnesses:,} certified shift intervals, gain >= {BETA}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check()
