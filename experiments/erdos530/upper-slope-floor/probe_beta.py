"""Probe (exploration): at which reflected centers does the slope3 certificate fail for a gain beta?

Usage: python3 -B probe_beta.py BETAS LENGTHS
  BETAS   comma-separated gains in units of 1/10000, e.g. 2716,2718
  LENGTHS comma-separated lengths n >= 288, e.g. 288,289,290,300

For each (beta, n) it runs the unchanged integer check `check_centers` of
../upper-slope3/certificate.py on every reflected center i in [max(0, n-768), n//2]
(not the capped-center cut checks) and prints the centers whose check fails.
"""

import sys
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "upper-slope3"))
import certificate as base  # noqa: E402


def failing_centers(args):
    beta, n = args
    base.BETA = beta
    bad = []
    for i in range(max(0, n - base.CAP), n // 2 + 1):
        try:
            base.check_centers(n, [i])
        except AssertionError:
            bad.append(i)
    return beta, n, bad


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    betas = [Fraction(int(x), 10000) for x in sys.argv[1].split(",")]
    lengths = [int(x) for x in sys.argv[2].split(",")]
    assert min(lengths) >= base.MIN_LENGTH
    with Pool(min(4, len(betas) * len(lengths))) as pool:
        for beta, n, bad in pool.imap(failing_centers, [(b, n) for b in betas for n in lengths]):
            print(f"beta={beta} n={n}: failing centers {bad if bad else 'none'}", flush=True)


if __name__ == "__main__":
    main()
