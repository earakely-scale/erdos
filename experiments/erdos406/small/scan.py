"""Erdős #406: powers of 2 whose base-3 digits avoid 2 (resp. avoid 0), k <= K.

Usage: python3 -I scan.py [K]   (default K = 10000; K = 100000 runs in under a second)

For every k <= K it finds the lowest base-3 digit 2 and the lowest digit 0 of 2^k.
It prints the exponents with no digit 2, the exponents with no digit 0, and the largest
position of a first 2 and of a first 0 seen. ErdosSwarm/Erdos406Small.lean walks the
lowest 40 digits, so the last line must show both positions below 40.
Stdlib only.
"""
import sys

K = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
LOW = 60
M = 3 ** LOW


def first(n, d, full):
    """Position of the lowest base-3 digit d of n (-1 if none, None if cut off)."""
    j = 0
    while n:
        if n % 3 == d:
            return j
        n //= 3
        j += 1
        if not full and j >= LOW:
            return None
    return -1 if full else None


no2, no0 = [], []
max2 = max0 = 0
for k in range(K + 1):
    # the lowest LOW digits of 2^k are those of 2^k mod 3^LOW (all of them when 2^k < 3^LOW)
    r, full = (2 ** k, True) if k <= 90 else (pow(2, k, M), False)
    a, b = first(r, 2, full), first(r, 0, full)
    if a is None:
        a = first(2 ** k, 2, True)
    if b is None:
        b = first(2 ** k, 0, True)
    if a == -1:
        no2.append(k)
    else:
        max2 = max(max2, a)
    if b == -1:
        no0.append(k)
    else:
        max0 = max(max0, b)

print("k <= %d with base-3 digits in {0,1}:" % K, no2)
print("k <= %d with base-3 digits in {1,2}:" % K, no0)
print("largest position of a first 2: %d, of a first 0: %d" % (max2, max0))
assert no2 == [0, 2, 8] and no0 == [0, 1, 2, 3, 4, 15]
assert max2 < 40 and max0 < 40
