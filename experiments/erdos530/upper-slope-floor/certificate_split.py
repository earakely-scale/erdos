"""Certify the four-fifths split for the terminal slope in Erdős problem 530."""

import os
import sys
from fractions import Fraction as F
from multiprocessing import Pool
from pathlib import Path
from runpy import run_path

PARENT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PARENT / "upper-slope3"))
import certificate as kernel

SPLIT = F(4, 5)
XI = F(1, 1024)
GAIN = F(2721, 10000)
MIN_LENGTH = 300


def check_counting():
    endpoint = run_path(str(PARENT / "upper-slope-floor" / "endpoint_split.py"))
    r_min = F(MIN_LENGTH, kernel.MESH)
    rho = F(kernel.STRIDE, 2 * kernel.MESH)
    assert r_min == 1 / SPLIT and rho == endpoint["RHO"] == F(1, 480)
    loss = rho**2 / r_min
    delta = (GAIN - loss) / 2
    slope = 1 / delta
    q = 1 - delta
    assert loss == F(1, 288000)
    assert slope == endpoint["slope"](GAIN, r_min) == F(2880000, 391819)
    assert F(7, 5)**2 < 2 and 0 < delta < 1
    assert endpoint["side_conditions"](slope, XI) and q > F(43, 50)
    left, right = (endpoint["margin"](slope, b, XI) for b in (SPLIT, F(1)))
    assert left > 0 and right > 0 and delta**2 - F(9, 2) * delta < 0
    print(f"counting margins at b=4/5 and b=1: {left}, {right}")
    print(f"rounding loss {loss}, slope {slope}, q={q}", flush=True)


def configure_kernel():
    # Pool initializers also install these parameters under spawn or forkserver.
    kernel.MIN_LENGTH = MIN_LENGTH
    kernel.BETA = GAIN


def verify():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    assert Path(kernel.__file__).resolve() == (PARENT / "upper-slope3/certificate.py").resolve()
    assert kernel.STRIDE == 1 and kernel.MESH == 240 and kernel.CAP == 768
    check_counting()
    configure_kernel()
    kernel.self_check()
    lengths = range(MIN_LENGTH, 2 * kernel.CAP + 1)
    reach = kernel.WIDTH + kernel.DEPTH
    arm_pairs = intervals = shifts = extensible = 0
    workers = int(os.environ.get("WORKERS", "2"))
    with Pool(workers, initializer=configure_kernel) as pool:
        for n, row in zip(lengths, pool.imap(kernel.check_length, lengths), strict=True):
            pairs, witnesses, cases, stretch = row
            assert pairs == n // 2 - max(0, n - kernel.CAP) + 1
            assert cases == pairs * min(n + 1, 2 * reach + 1)
            assert 0 < witnesses <= cases and stretch == int(n >= kernel.CAP)
            arm_pairs += pairs
            intervals += witnesses
            shifts += cases
            extensible += stretch
            if (n - MIN_LENGTH + 1) % 100 == 0:
                print(f"verified lengths {MIN_LENGTH}..{n}", flush=True)
    print(f"{len(lengths):,} lengths, {arm_pairs:,} reflected arm pairs, "
          f"{extensible:,} extensible centers")
    print(f"{shifts:,} center/shift cases, {intervals:,} certified shift intervals, "
          f"gain >= {GAIN}")


if __name__ == "__main__":
    verify()
