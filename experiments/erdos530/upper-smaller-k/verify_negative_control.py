"""Negative controls for verify_independent.py: the tests must be able to fail.

1. Minorant: taking the forward score of the y > t line one node closer to
   the center (distance |i-j|-1) must be caught by the random comparison with
   formula (2).  (A one-node shift of the cut-probability index is too small
   an error for this random test: it changes the ordinate by a relative
   10^-4, below the chord slack at most sample points.  Those indices rest on
   the paper argument in VERIFY.md.)
2. Test (6): with s lowered from 38.49 to 38.3 (R = 100), the same witness
   search must no longer certify cell 820, the tightest cell.  (A failed
   witness is not a proof that s = 38.3 is impossible; it shows the margin
   reported for s = 38.49 is not an artefact.)

    python3 -B experiments/erdos530/upper-smaller-k/verify_negative_control.py
"""

import os
import random
import sys
from fractions import Fraction as Fr

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_independent as V  # noqa: E402


def surplus(row, i):
    z = row.ordinates(i).reshape(-1, 1)
    A = np.rint(row.witnesses(z.astype(float) / V.ZS) * V.AS).astype(np.int64)
    prod = row.product(A, False)[:, 0].tolist()
    Ac = A[:, 0].tolist()
    lvl = min((V.ZS // V.AS) * p + row.Dn * zz for p, zz in zip(prod, z[:, 0].tolist()))
    level = Fr(lvl, row.Dn * V.ZS)
    energy = Fr(sum(x * y for x, y in zip(Ac, prod)), row.Dn * V.AS**2)
    const = row.R * row.L_int + row.W0 / V.HOST + 2 * row.s * (row.s + V.r_CUT * row.gstar)
    return (2 * (row.R - 1) * level - energy - const) / (2 * row.s)


if __name__ == "__main__":
    row = V.Row(100)
    good = surplus(row, 820)
    assert good > 0
    honest = row.ordinates

    def shifted(i):
        j = np.arange(row.n)
        dist = np.abs(j - i)
        P, Mn = row.plus[dist], row.minus[dist]
        lo, hi = int(row.cdf(i - 1)), int(row.cdf(i))
        D2 = 2 * row.Dq
        near = np.maximum(dist - 1, 0)
        wrong = ((D2 - hi - row.cdf(j + 1)) * row.plus[near] + 2 * lo * Mn) // D2
        return np.where(j > i, wrong, honest(i))

    row.ordinates = shifted
    try:
        V.check_minorant(row, 4000, random.Random(7), out=open(os.devnull, "w"))
    except AssertionError as err:
        print("control 1: a score taken one node too close is caught at (t, y, gap) =", err)
    else:
        raise SystemExit("control 1 FAILED: the wrong ordinates were not detected")
    V.ROWS[100]["s"] = Fr("38.3")
    low = surplus(V.Row(100), 820)
    print(f"control 2: cell 820 surplus/(2s) is {float(good):.6f} at s=38.49 and "
          f"{float(low):.6f} at s=38.3")
    assert low < 0
    print("verify_negative_control: both controls behave as expected")
