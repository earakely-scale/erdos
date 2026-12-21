"""Reproduce the scaled-prime slot bounds and tables in DENSITY4_CSTAR.md."""
from math import gcd
from pathlib import Path
import re
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import density4_hfree as hf
import density4_hfree_k as hk


def product_bound(primes, P):
    """Number of factors and smallest position difference attaining it."""
    gap = 1
    for n, q in enumerate(primes):
        if gap * q >= P:
            return n, gap
        gap *= q
    return len(primes), gap


def scaled_layout(base, degree):
    g = 2 * max(pool["S"] for pool in base) + 1
    # First prime q with q**degree >= g, then the next k-1 primes.
    cutoff = next(n for n in range(2, g + 1) if n ** degree >= g)
    primes = hf.primes_above(cutoff - 1, len(base))
    assert primes[0] ** degree >= g
    pools = [dict(pool, sig=g * q) for pool, q in zip(base, primes)]
    return pools, primes


def foreign_periods(pools, j):
    """Check solvability for all offset pairs before allocating any Delta array."""
    source = pools[j]
    periods = []
    for i, other in enumerate(pools):
        if i == j:
            continue
        common = gcd(source["sig"], other["sig"])
        src = {e % common: e for e in source["E"]}
        dst = {r % common: r for r in other["E"]}
        assert len(src) == len(source["E"]) and len(dst) == len(other["E"])
        assert src.keys() & dst.keys() == {0} and src[0] == dst[0] == 0
        assert other["E"][0] == 6
        # The sole compatible pair is (0,0). Its first positive solution
        # and period for source["sig"] * Delta == 0 mod other["sig"] coincide.
        periods.append(other["sig"] // common)
    return periods


def check_grid(pools, primes, degree, Ps):
    maxima = dict.fromkeys(Ps, 0)
    for j in range(len(pools)):
        counts = np.zeros(max(Ps), dtype=np.uint16)
        periods = foreign_periods(pools, j)
        for step in periods:
            counts[step::step] += 1
        foreign = primes[:j] + primes[j + 1:]
        for P in Ps:
            observed = int(counts[1:P].max())
            predicted, gap = product_bound(foreign, P)
            assert observed == predicted == counts[gap]
            maxima[P] = max(maxima[P], observed)

    for P, observed in maxima.items():
        predicted, gap = product_bound(primes[:-1], P)
        assert predicted == observed
        assert hf.direct(pools, len(pools) - 1, pools[-1]["sig"] * gap) == (
            6 * observed, observed, observed)
        power, t = 1, 0
        while power < P:
            power *= pools[0]["sig"]
            t += 1
        assert observed <= min(len(pools) - 1, (degree + 1) * t - 1)
    return maxima


def check_small(pools, primes):
    # Use the upstream general congruence solver on unreduced offset pairs.
    P = primes[-1] + 2
    for j in range(len(pools)):
        result, gap0 = hf.pool_H(pools, j, P)
        assert gap0 == 0
        for e, (H, C, H6) in result.items():
            for gap in range(0 if e > 0 else 1, P):
                c = 0
                if e == 0:
                    c = sum(gap % q == 0 for i, q in enumerate(primes) if i != j)
                assert (H[gap], C[gap], H6[gap]) == (6 * c, c, c)


def baseline_maxima():
    rows = {}
    for filename, prefix in [("density4_hfree.log", "B "), ("density4_hfree_k.log", "")]:
        for line in (HERE / filename).read_text().splitlines():
            m = re.match(prefix + r"k=\s*(\d+) P=\s*(\d+) .*? maxH=(\d+) ", line)
            if m:
                k, P, H = map(int, m.groups())
                rows[k, P] = H
    return rows


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    ks = [k for k in hk.KBAND if k <= 128]
    rulers = list(hk.greedy(max(ks)))
    hk.check(rulers)
    original = baseline_maxima()
    print("# B = accepted layout B. Columns d1,d2 use scaled primes.")
    for k in ks:
        base = hf.layout(rulers[:k], "B")
        Ps = list(hk.PS)
        if k in hk.KT:
            Ps.append(base[0]["sig"] ** 2)
        b_band = hk.band(base)[0]
        maxima = []
        print(f"k={k} S={max(pool['S'] for pool in base)} B_band_H={b_band}")
        for degree in (1, 2):
            pools, primes = scaled_layout(base, degree)
            if k == ks[0]:
                check_small(pools, primes)
            band_H = hk.band(pools)[0]
            assert band_H == 0
            maxima.append(check_grid(pools, primes, degree, Ps))
            print(f"  d={degree} sigma_min={pools[0]['sig']} sigma_max={pools[-1]['sig']}"
                  f" slot_factor={primes[-1]} band_H={band_H}")
        for P in Ps:
            print(f"  P={P} B_H={original[k, P]} d1_H={6 * maxima[0][P]} d2_H={6 * maxima[1][P]}")
    print("# All source offsets and position differences checked on every row.")


if __name__ == "__main__":
    main()
