"""Re-run the slope3 integer certificate with a larger gain beta = 2716/10000.

The kernel, transfer table, dual iteration and covering logic are imported unchanged from
../upper-slope3/certificate.py.  Only the constant BETA (the right-hand side gain in the
energy inequality (5)) is raised from 271/1000 to 2716/10000.  BETA enters only through
cost_limit in check_centers, which is read from the module global at call time; each
worker sets it again before checking a length, so the result does not depend on the
multiprocessing start method.
"""

import os
import sys
import time
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "upper-slope3"))
import certificate as base  # noqa: E402

BETA = Fraction(2716, 10000)


def check_length(n):
    base.BETA = BETA
    return n, base.check_length(n)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    assert base.STRIDE == 1 and base.MESH == 240 and base.MIN_LENGTH == 288
    base.BETA = BETA
    base.self_check()
    lengths = list(range(base.MIN_LENGTH, 2*base.CAP + 1))
    workers = int(os.environ.get("WORKERS", os.cpu_count() or 1))
    start = time.time()
    results = {}
    with Pool(workers) as pool:
        for n, row in pool.imap_unordered(check_length, lengths[::-1], chunksize=1):
            results[n] = row
            if len(results) % 100 == 0:
                print(f"  {len(results)} lengths done, {time.time()-start:.0f}s", flush=True)
    assert sorted(results) == lengths
    base_pairs, witnesses, shifts, stretch = (sum(col) for col in zip(*results.values()))
    assert base_pairs == sum(1 for left in range(base.CAP+1) for right in range(left, base.CAP+1)
                             if left+right >= base.MIN_LENGTH)
    assert stretch == base.CAP + 1
    print(f"{len(lengths):,} lengths, {base_pairs:,} reflected arm pairs at the certified radii, "
          f"{stretch:,} extensible centers")
    print(f"{shifts:,} center/shift cases, {witnesses:,} certified shift intervals, "
          f"gain >= {BETA}")


if __name__ == "__main__":
    main()
