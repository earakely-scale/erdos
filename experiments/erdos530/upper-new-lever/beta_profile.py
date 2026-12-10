"""Exploration: the largest gain beta (in units of 1/10000) for which every reflected
center at length n passes slope3's integer check_centers. Usage: beta_profile.py LO HI n1,n2,..."""
import sys, time
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "upper-slope3"))
import certificate as base

def passes(beta, n):
    base.BETA = beta
    for i in range(max(0, n - base.CAP), n // 2 + 1):
        try:
            base.check_centers(n, [i])
        except AssertionError:
            return False, i
    return True, None

def profile(args):
    lo, hi, n = args   # lo passes (assumed), hi fails (assumed); bisect
    t0 = time.time()
    ok, _ = passes(Fraction(lo, 10000), n)
    if not ok:
        return n, None, f"lo={lo} fails", time.time() - t0
    while hi - lo > 1:
        mid = (lo + hi) // 2
        ok, i = passes(Fraction(mid, 10000), n)
        if ok: lo = mid
        else: hi = mid
    return n, lo, hi, time.time() - t0

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    ns = [int(x) for x in sys.argv[3].split(",")]
    with Pool(int(sys.argv[4]) if len(sys.argv) > 4 else 3) as pool:
        for n, b, h, dt in pool.imap_unordered(profile, [(lo, hi, n) for n in ns]):
            print(f"n={n} R={Fraction(n,240)} b=1/R={float(Fraction(240,n)):.4f}: max beta = {b}/10000 (fails at {h}) [{dt:.0f}s]", flush=True)
