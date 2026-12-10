"""Exact checks of Theorem 5'' and the finite rows with the larger gain beta = 2716/10000.

This reuses ../upper-slope3/check.py unchanged.  Its constants DELTA, Q, RHO, R_MIN are
computed at load time from certificate.BETA, so we raise BETA in the (unchanged) slope3
certificate module first and then load check.py.  The functions check_global_count,
fixtures and finite are then run verbatim with the new DELTA and Q.  Only the constant
asserts of slope3's check() are replaced (they pin the old q), and the rows are re-tuned.
"""

import sys
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

SLOPE3 = Path(__file__).resolve().parent.parent / "upper-slope3"
sys.path.insert(0, str(SLOPE3))
import certificate as base  # noqa: E402

assert Path(base.__file__).resolve().parent == SLOPE3
BETA = F(2716, 10000)
base.BETA = BETA
s3 = run_path(str(SLOPE3 / "check.py"))
assert s3["BETA"] == BETA

DELTA, Q, RHO, R_MIN, SPLIT = s3["DELTA"], s3["Q"], s3["RHO"], s3["R_MIN"], s3["SPLIT"]

# Exponent of m0, first and final levels, width slack, target increment, coefficient.
ROWS = (
    (107, 17 << 24, 1 << 17, ".00107", ".0094", ".94"),
    (116, 17 << 27, 31 << 14, ".00071", ".0047", ".935"),
    (136, 27 << 33, 17 << 19, ".000213", ".001065", ".931"),
    (166, 27 << 43, 9 << 26, ".0000298", ".000141", ".93"),
    (172, 27 << 45, 1 << 30, ".000012", ".0001", ".9299"),
    (180, 17 << 48, 1 << 32, ".0000125", ".000057", ".92985"),
    (204, 17 << 56, 1 << 37, ".00000312", ".000013", ".9298"),
    # New rows below the old limit 0.92978590, possible only with the new q.
    (180, 17 << 48, 1 << 32, ".0000125", ".000057", ".9297"),
    (204, 17 << 56, 1 << 37, ".00000312", ".000013", ".92965"),
    (220, 17 << 60, 1 << 40, ".0000008", ".000005", ".92964"),
)


def check():
    threshold = s3["threshold"]
    assert threshold["small_log_bounds"](F(2))[1] < threshold["LOG2_HI"]
    assert base.STRIDE == 1 and RHO == F(1, 480) and R_MIN == F(6, 5) == 1/SPLIT
    assert DELTA == (BETA - RHO**2/R_MIN)/2
    assert Q == F(59733629, 69120000) and 1/DELTA == F(69120000, 9386371)
    assert 1/DELTA < F(73639, 10000) < F(13824000, 1873127)
    assert F(".92962455")**2 < Q < F(".92962456")**2
    s3["check_global_count"]()
    assert (Q-F(1, 1024))**2 > (1+F(1, 16)-Q**2/2+F(1, 4096))*(1+F(9, 10*12))
    s3["fixtures"]()
    for b, first, level, eta, gamma, coeff in ROWS:
        s3["finite"](b, first, level, F(eta), F(gamma), F(coeff))
    print(f"delta = {DELTA}, slope 1/delta = {1/DELTA} < 7.3639, sqrt(q) < 0.92962456")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check()
