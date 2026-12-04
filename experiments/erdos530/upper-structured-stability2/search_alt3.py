"""Exhaustive test of the projected-progression alternative on the two accepted witnesses.

Alternative 3 (Theorem B of ../upper-structured-stability/NOTES.md) asks for M/2 <= v <= 2M, a
progression phi(j) = u + d*j mod v injective on I_L with sqrt(L) <= H0*k, and an integer Sidon
B0 in I_L with |B0| >= (1 - tau) sqrt(L) and d_v(S, phi(B0)) <= m/100.

Necessary for it: at least k - floor(m/100) sites of S have pairwise distinct residues
u + d*j with all j in one window of at most Lmax = floor((101k/100)^2) consecutive integers
(the larger of the two caps), and these j form an integer Sidon set (they lie in B0).

If g = gcd(d, v) > 1 the sites used are congruent modulo g, and v/g >= L >= C(k - edits, 2) + 1
bounds g; the script lists every such g for which one class holds enough sites.  Otherwise d is
a unit and j = e*(x - u) mod v with e = 1/d; e and v - e give mirror images, so 1 <= e <= v/2
suffices.  Every multiplier e in that range is tried (units or not; a superset).

Needs numpy.  About 3 minutes on 4 cores for the second witness.
Run:  python3 -B experiments/erdos530/upper-structured-stability2/search_alt3.py
"""
import os
import sys
import time
from collections import defaultdict
from math import gcd
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "upper-structured-stability"))
from check import WITNESSES  # noqa: E402  (accepted coordinates, not copied)


def parameters(M, k):
    edits = 0
    while (100 * (edits + 1)) ** 2 <= M:      # floor(sqrt(M)/100)
        edits += 1
    lmax = (101 * k) ** 2 // 100 ** 2         # floor((101k/100)^2) >= floor((201k/200)^2)
    return edits, lmax


def scan(args):
    """All multipliers e for one modulus v that pass the window test."""
    v, sites, edits, lmax = args
    S = np.array(sites, dtype=np.int64)
    hits = []
    for lo in range(1, v // 2 + 1, 4096):
        e = np.arange(lo, min(lo + 4096, v // 2 + 1), dtype=np.int64)
        J = (e[:, None] * S[None, :]) % v
        J.sort(axis=1)
        gaps = np.empty_like(J)
        gaps[:, :-1] = J[:, 1:] - J[:, :-1]
        gaps[:, -1] = J[:, 0] + v - J[:, -1]
        free = gaps.copy()
        for t in range(1, edits + 1):          # dropping t points merges t+1 cyclic gaps
            free = free + np.roll(gaps, -t, axis=1)
        best = free.max(axis=1)                # span of the remaining points is v - best
        for i in np.nonzero(v - best <= lmax - 1)[0]:
            hits.append((v, int(e[i])))
    return hits


def sidon_after_removals(index, allowed):
    """Can at most `allowed` removals make the list of integers distinct with distinct pair sums?"""
    n = len(index)
    by_sum = defaultdict(list)
    for a in range(n):
        for b in range(a, n):
            by_sum[index[a] + index[b]].append((a, b))
    clashes = [pairs for pairs in by_sum.values() if len(pairs) > 1]
    if not clashes:
        return True
    if allowed == 0:
        return False
    # one of the positions in the first clash has to go
    for a in sorted({a for pair in clashes[0] for a in pair}):
        if sidon_after_removals(index[:a] + index[a + 1:], allowed - 1):
            return True
    return False


def windows(v, e, sites, edits, lmax):
    """For each site, the run of sites (in cyclic order of index) within lmax - 1 of its index."""
    k = len(sites)
    J = sorted((e * x) % v for x in sites)
    found = []
    for start in range(k):
        run = []
        for t in range(k):
            j = (J[(start + t) % k] - J[start]) % v
            if t and j < run[-1]:
                break
            if j > lmax - 1:
                break
            run.append(j)
        if len(run) >= k - edits:
            found.append(run)
    return found


def main():
    for c, _density, _rho, M, sites in WITNESSES:
        k = len(sites)
        edits, lmax = parameters(M, k)
        t0 = time.time()
        with Pool() as pool:
            jobs = ((v, sites, edits, lmax) for v in range((M + 1) // 2, 2 * M + 1))
            hits = sorted(h for part in pool.imap_unordered(scan, jobs, chunksize=64) for h in part)
        good = []
        for v, e in hits:
            for run in windows(v, e, sites, edits, lmax):
                if sidon_after_removals(run, edits - (k - len(run))):
                    good.append((v, e, gcd(e, v), run[-1] + 1, len(run)))
        good = sorted(set(good))
        lmin = (k - edits) * (k - edits - 1) // 2 + 1
        classes = []
        for g in range(2, 2 * M // lmin + 1):
            largest = max(sum(1 for x in sites if x % g == r) for r in range(g))
            if largest >= k - edits:
                classes.append((g, largest))
        print(f"c={c}: M={M}, k={k}, edits allowed {edits}, window cap {lmax}; "
              f"{len(hits)} pairs (v, e) pass the window test, {len(good)} of them with an "
              f"integer Sidon index set; classes modulo g>=2 holding k-edits sites: {classes}; "
              f"{time.time() - t0:.0f} s")
        for v, e, g, length, size in good:
            print(f"    v={v}, e={e}, gcd={g}, window length {length}, {size} sites")


if __name__ == "__main__":
    main()
