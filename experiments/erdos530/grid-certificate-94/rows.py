"""Decode charge proposals and check a whole interval of centers with integers."""

from fractions import Fraction
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upper-slope"))
import grid

D = grid.UNIT
K = grid.DEN
P = K * 82**2
RADIUS = 288
MERGE = 192
STEP = 16
ITERATIONS = (0, 2, 4, 8, 16, 32)
BOTH = 1160
CAPS = (912, 1000, 1100, 1160, 1280, 1400, 1520, 1600, 1720, 1860)


def seed(profiles, n, lo, hi):
    """Superpose endpoint and center profiles, using a merged left profile near zero."""
    mid = (lo + hi) // 2
    end = np.asarray(profiles["end"], dtype=np.int64) - D
    c = np.full(n + 1, D, dtype=np.int64)
    c[-len(end):] += end[::-1]
    if mid < MERGE:
        anchor = mid // STEP
        left = np.asarray(profiles["merged"][anchor], dtype=np.int64) - D
        count = min(n + 1, len(left))
        c[:count] += left[:count]
    else:
        c[:len(end)] += end
        center = np.asarray(profiles["center"], dtype=np.int64) - D
        start, stop = max(0, mid - RADIUS), min(n, mid + RADIUS) + 1
        c[start:stop] += center[start-mid+RADIUS:stop-mid+RADIUS]
    return np.maximum(c, 0)


def local_terms(n, lo, hi):
    j = np.arange(n + 1, dtype=np.int64)
    far = np.maximum(abs(j - lo), abs(j - hi))
    # Round this small scalar down, giving a lower bound for the true local term.
    gain = (160 * D * max(81-hi, 0)**2) // 82**2
    return 160 * D * grid.kernel(far) + gain * grid.transfer(far)


def refine(c, local, steps):
    # A dyadic Richardson iteration, with projection onto nonnegative charges.
    for _ in range(steps):
        residual = K*D - grid.potential(c[None, :])[0] - local
        c = np.maximum(0, c + ((residual + 2**18) >> 19))
    return c


def repair(c, local, cuts):
    c = c.copy()
    for cut in cuts:
        c[cut-372:cut+373] = D
    deficit = np.maximum(0, K*D - grid.potential(c[None, :])[0] - local)
    diagonal = int(grid.kernel(np.int64(0)))
    reciprocal = (2**40 + diagonal - 1) // diagonal
    return c + ((deficit * reciprocal + 2**40 - 1) >> 40)


def decode(profiles, n, lo, hi, steps, cuts):
    local = local_terms(n, lo, hi)
    return repair(refine(seed(profiles, n, lo, hi), local, steps), local, cuts)


def gain(n, lo, hi, c):
    """A conservative rational lower bound for n/320 - energy - max(common-shift price)."""
    value = grid.potential(c[None, :])[0]
    # Limit each fixed-width sum before accumulating in unbounded integers.
    products = c * value
    subtotal = np.add.reduceat(products, np.arange(0, n+1, 32))
    energy = sum(map(int, subtotal))
    j = np.arange(max(0, lo-185), min(n, hi+185)+1, dtype=np.int64)
    near = np.maximum(0, np.maximum(lo-j, j-hi))
    penalty = grid.shift_price(grid.transfer(near), c[j], n)
    return Fraction(n, 320) - Fraction(energy, 320*K*D**2) - penalty


def find_row(profiles, n, lo, hi, cuts=()):
    local = local_terms(n, lo, hi)
    c = seed(profiles, n, lo, hi)
    previous = 0
    for steps in ITERATIONS:
        c = refine(c, local, steps-previous)
        previous = steps
        fixed = repair(c, local, cuts)
        if any(np.any(fixed[cut-186:cut+187] != D) for cut in cuts):
            continue
        if np.max(fixed) <= 4*D and gain(n, lo, hi, fixed) > grid.BETA:
            return steps
    return None
