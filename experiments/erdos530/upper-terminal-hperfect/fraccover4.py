"""Exact fractional nhp cover and packing for EP2's eleven-row Mobius host. See FRACCOVER4.md.

Imports fraccover3.py unchanged: its closed-form weights and masses, the pruned light-odd-cycle
cover check and fraccover2's certified packing.  The only new input is k=11, whose expected
value is FRACCOVER3's conjectured closed form, asserted exactly in rationals.
"""
from fractions import Fraction
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fraccover3


def closed_form(k):
    """FRACCOVER3's conjecture: k/2 - k^2/(2(k+1)) (1-2/k)^m with m = floor(k/2)."""
    return Fraction(k, 2) - Fraction(k * k, 2 * (k + 1)) * Fraction(k - 2, k) ** (k // 2)


if __name__ == "__main__":
    # The closed form reproduces the proved values of FRACCOVER2/3 at k = 3, 5, 7, 9.
    proved = {3: Fraction(9, 8), 5: Fraction(7, 4), 7: Fraction(267, 112), 9: Fraction(4889, 1620)}
    assert all(closed_form(k) == v for k, v in proved.items())
    fraccover3.algebra_check(25)
    ks = [int(a) for a in sys.argv[1:]] or [11]
    for k in ks:
        print(f"k={k}: closed form {closed_form(k)} = {float(closed_form(k)):.6f}")
        fraccover3.check(k, closed_form(k))
