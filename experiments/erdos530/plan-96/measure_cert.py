"""Measure the size of the two-tent certificate of upper-deletion-sharper/check.py (not a proof).

Replays check_grid's block schedule with a copy of `certify` that also returns the charges,
and records: passing blocks, total stored charge entries, entries differing from UNIT,
entries outside a 144-node band at each end and around the block's centers, and run time."""
import importlib.util, sys, time
import numpy as np
spec = importlib.util.spec_from_file_location("chk", sys.argv[1])
chk = importlib.util.module_from_spec(spec); spec.loader.exec_module(chk)
from fractions import Fraction
UNIT, SPAN, CAP, MESH = chk.UNIT, chk.SPAN, chk.CAP, chk.MESH
stats = dict(blocks=0, entries=0, nonunit=0, nonunit_far=0, maxc=0, bits=0)

def certify(length, blocks, seams=()):
    nodes = np.arange(length + 1, dtype=np.int64)
    lo, hi = np.asarray(blocks, dtype=np.int64).T
    distance = np.maximum(abs(nodes - lo[:, None]), abs(nodes - hi[:, None]))
    local = 75 * UNIT * chk.kernel(distance)
    target = chk.ROW_SUM * UNIT
    charges = np.full(distance.shape, UNIT, dtype=np.int64)
    for _ in range(28):
        residual = target - chk.potential(charges) - local
        charges = np.maximum(0, charges + residual // chk.ROW_SUM)
    for cut in seams:
        charges[:, cut - 2 * SPAN: cut + 2 * SPAN + 1] = UNIT
    residual = np.maximum(0, target - chk.potential(charges) - local)
    sw = chk.DIAGONAL + SPAN
    charges += (residual + sw - 1) // sw
    value = chk.potential(charges)
    ok_pot = np.all(value + local >= target, axis=1)
    energy = (charges * value).sum(axis=1)
    limit = int((Fraction(length, MESH) - 2 - chk.MARGIN) * chk.ENERGY_DEN)
    ok = (energy <= limit) & ok_pot
    for r in np.nonzero(ok)[0]:
        c = charges[r]
        stats['blocks'] += 1
        stats['entries'] += c.size
        nu = c != UNIT
        stats['nonunit'] += int(nu.sum())
        far = (nodes >= 2 * SPAN) & (nodes <= length - 2 * SPAN) & (distance[r] >= 2 * SPAN)
        stats['nonunit_far'] += int((nu & far).sum())
        stats['maxc'] = max(stats['maxc'], int(c.max()))
        stats['bits'] += int(np.ceil(np.log2(np.abs(c - UNIT) + 1)).sum()) + c.size
    return ok

chk.certify = certify
t0 = time.time()
chk.check_grid()
print("seconds", round(time.time() - t0, 1))
print(stats)
print("approx MB as decimal source:", round(stats['entries'] * 7 / 1e6, 1))
