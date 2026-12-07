"""Measure the slack of the two-tent certificate of upper-deletion-sharper/check.py (not a proof).

Variant of measure_cert.py: for every passing block of check_grid's schedule, record the
energy slack (n/12 - 2 - 1/50) - c^T G c of its charges, and print its minimum per range of
lengths n' and per distance of the block from the left end.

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
slack = []  # (length, lo, hi, energy slack)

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
        slack.append((length, int(lo[r]), int(hi[r]), float(Fraction(int(limit - energy[r]), chk.ENERGY_DEN))))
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
print("blocks", len(slack), "min energy slack", min(x[3] for x in slack))
for a, b in [(150, 200), (200, 300), (300, 400), (400, 600), (600, 900), (900, 1200), (1200, 1441)]:
    sub = [x for x in slack if a <= x[0] < b]
    w = min(sub, key=lambda x: x[3])
    print(f"lengths [{a},{b}): blocks {len(sub)}, min slack {w[3]:.5f} at n'={w[0]} centres {w[1]}..{w[2]}, median {sorted(x[3] for x in sub)[len(sub)//2]:.4f}")
for a, b in [(0, 50), (50, 150), (150, 300), (300, 721)]:
    sub = [x for x in slack if a <= x[1] < b]
    w = min(sub, key=lambda x: x[3])
    print(f"left arm [{a},{b}): blocks {len(sub)}, min slack {w[3]:.5f} at n'={w[0]} centres {w[1]}..{w[2]}")
