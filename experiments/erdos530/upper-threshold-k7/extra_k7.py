"""Extras: class 2 against 99% of the class-1 rate, and the m -> infinity limit of the class-1 rate."""
import sys
sys.path.insert(0, sys.argv[1])
import verify_k7 as V
from fractions import Fraction as Q
for den in (78, 80):
    q = (V.KAPPA / Q(den - 1, den)) ** 2
    a = Q(1218718885, 10**9)  # upper bound for a, from verify_k7.log
    y = V.tilt(q, 1 - V.LAMS, a, Q(0))
    lim = V.lemma2_rate_lo(q, y, 1 - V.LAMS, a, Q(0))
    # class 2 at f_m = 64 m^(-5/32), m = 2^256: rec = 64 * 2^-40
    rec = Q(64, 2**40)
    y1 = V.tilt(q, 1 - V.LAMS, a, rec)
    r1 = V.lemma2_rate_lo(q, y1, 1 - V.LAMS, a, rec)
    budget = r1 * Q(99, 100)
    stack, n, worst = [(V.LAM0, V.LAMS)], 0, None
    while stack:
        lo, hi = stack.pop()
        al, nn = 1 - lo, min(a, 1 + 96 * hi)
        yy = V.tilt(q, al, nn, rec)
        r = V.lemma2_rate_lo(q, yy, al, nn, rec)
        if r > budget:
            n += 1; worst = r if worst is None else min(worst, r)
        else:
            mid = (lo + hi) / 2
            stack += [(mid, hi), (lo, mid)]
    print(f"{den-1}/{den}: class-1 rate at m=2^256 >= {float(r1):.4e}; limit (f_m=0) >= {float(lim):.4e}; "
          f"class 2 > 0.99 * class-1 rate in {n} pieces (min {float(worst):.4e})", flush=True)
