"""Independent cross-check for Erdős #308 (ErdosSwarm/Erdos308Small.lean), no pruning used.
For N <= NB (default 28) it computes every subset sum of {1/n : n <= N} exactly (scaled by
lcm(1..N)) and compares the representable integers with the table proved in Lean:
m = 1 (N <= 5), 2 (6 <= N <= 23), 3 (24 <= N <= 59). Standard library only.
Usage: python3 -I check.py [NB]"""
import sys
from math import lcm
if not __debug__:
    raise SystemExit("run without -O: the checks use assert")
NB = int(sys.argv[1]) if len(sys.argv) > 1 else 28
def table(N): return 1 if N <= 5 else 2 if N <= 23 else 3
bad = 0
for N in range(1, NB + 1):
    L = lcm(*range(1, N + 1))
    sums = {0}
    for n in range(1, N + 1):
        c = L // n
        sums |= {s + c for s in sums}
    rep = sorted(s // L for s in sums if s % L == 0 and s > 0)
    ok = rep == list(range(1, table(N) + 1))
    bad += not ok
    print(N, 'representable', rep, 'table m =', table(N), 'OK' if ok else 'MISMATCH', flush=True)
assert bad == 0
print('ALL OK')
