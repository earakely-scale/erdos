#!/usr/bin/env python3
"""Erdős #849: count the solutions n of C(n, k) = a with 1 <= k and 2k <= n.

Usage: python3 count.py [B]   (default B = 10**15)

1. Brute force over n <= 3003 and all 1 <= k <= n/2 (exact integers): the solution sets of
   a = 2, 6, 120, 3003 are {2}, {4, 6}, {10, 16, 120}, {14, 15, 78, 3003}, and t = 1..4 first
   occur at a = 2, 6, 120, 3003.
2. For every a <= B, the number of solutions is at most 4, and 3003 is the only a <= B with 4.
   Every a >= 2 has the k = 1 solution n = a, and k = 2 gives at most one n (C(n, 2) is strictly
   increasing). So t(a) >= 4 needs at least two solutions with k >= 3. The script lists every
   C(n, k) <= B with k >= 3, 2k <= n, groups them by value, and for each value with two or more
   adds the k = 2 solution (if 8a + 1 is a square) and the k = 1 solution.
"""
import sys
from collections import defaultdict
from math import comb, isqrt


def sols_brute(a, nmax):
    # C(n, k) increases in k for k <= n/2, so stop at the first value above a.
    out = set()
    for n in range(2, nmax + 1):
        for k in range(1, n // 2 + 1):
            c = comb(n, k)
            if c == a:
                out.add(n)
            if c >= a:
                break
    return out


def main():
    B = int(sys.argv[1]) if len(sys.argv) > 1 else 10**15
    expect = {2: {2}, 6: {4, 6}, 120: {10, 16, 120}, 3003: {14, 15, 78, 3003}}
    # Any solution has n <= a (C(n, k) >= n for 1 <= k <= n - 1), so nmax = a is complete.
    for a, s in expect.items():
        got = sols_brute(a, a)
        assert got == s, (a, got)
    # First occurrence of each t among a <= 3003.
    count = defaultdict(int)
    for n in range(2, 3004):
        for k in range(1, n // 2 + 1):
            c = comb(n, k)
            if c > 3003:
                break
            count[c] += 1
    first = {}
    for a in sorted(count):
        first.setdefault(count[a], a)
    assert first == {1: 2, 2: 6, 3: 120, 4: 3003}, first
    print("solution sets of 2, 6, 120, 3003: OK; first a with t = 1..4:", first)

    # Values C(n, k) <= B with k >= 3 and 2k <= n.
    big = defaultdict(list)
    k = 3
    while comb(2 * k, k) <= B:
        n = 2 * k
        while True:
            c = comb(n, k)
            if c > B:
                break
            big[c].append(n)
            n += 1
        k += 1
    best = defaultdict(list)
    for a, ns in big.items():
        if len(ns) < 2:
            continue
        t = len(ns) + 1  # k = 1
        m = isqrt(8 * a + 1)
        if m * m == 8 * a + 1:
            t += 1  # k = 2, n = (1 + m) / 2
        best[t].append(a)
    tmax = max(best)
    print(f"B = {B}: {len(big)} values with a k >= 3 solution; "
          f"max t = {tmax} at a = {sorted(best[tmax])}")
    assert tmax == 4 and best[4] == [3003]
    print("OK")


if __name__ == "__main__":
    main()
