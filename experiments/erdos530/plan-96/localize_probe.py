"""Probe (not a proof): do two-tent charges localized near the ends and the centre pass (10)?

For a long case, compute check.py-style charges, reset every charge farther than W nodes from
both ends and the centre to UNIT, repair upward, and test both inequalities of (10)."""
import importlib.util, sys
import numpy as np
from fractions import Fraction
spec = importlib.util.spec_from_file_location("chk", sys.argv[1])
chk = importlib.util.module_from_spec(spec); spec.loader.exec_module(chk)
UNIT, SPAN, MESH = chk.UNIT, chk.SPAN, chk.MESH

def run(length, ctr, W, iters=28):
    nodes = np.arange(length + 1, dtype=np.int64)
    distance = abs(nodes - ctr)[None, :]
    local = 75 * UNIT * chk.kernel(distance)
    target = chk.ROW_SUM * UNIT
    c = np.full(distance.shape, UNIT, dtype=np.int64)
    near = (nodes < W) | (nodes > length - W) | (abs(nodes - ctr) < W)
    for _ in range(iters):
        res = target - chk.potential(c) - local
        c = np.maximum(0, c + res // chk.ROW_SUM)
        c[:, ~near] = UNIT
    res = np.maximum(0, target - chk.potential(c) - local)
    sw = chk.DIAGONAL + SPAN
    c += (res + sw - 1) // sw
    v = chk.potential(c)
    ok_pot = bool(np.all(v + local >= target))
    energy = int((c * v).sum())
    limit = int((Fraction(length, MESH) - 2 - chk.MARGIN) * chk.ENERGY_DEN)
    nonunit = int((c != UNIT).sum())
    return ok_pot, energy <= limit, float(Fraction(limit - energy, chk.ENERGY_DEN)), nonunit

for W in [48, 72, 100, 144, 216, 288, 360]:
    for iters in [28]:
        print("W", W, "iters", iters, [(L, ctr) + run(L, ctr, W, iters) for L, ctr in [(1440, 720), (1200, 500), (1000, 300)]], flush=True)
