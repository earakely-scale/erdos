#!/usr/bin/env python3
"""Independent check of Erdős #677 for small m (no Lean).

FC `Erdos677.erdos_677`: for all m, n, k with k > 0 and m >= n + k,
M(m, k) != M(n, k), where M(n, k) = lcm(n + 1, ..., n + k).

1. brute(N): every m <= N, every 1 <= k <= m, every n <= m - k, with no shortcut.
2. walk(N): the walk of `ErdosSwarm.Erdos677Small` (`kLoop`): for each m, k runs from 1 until
   k > m or m + k is prime (a prime in (m, m + k] divides M(m, k) but no element of (n, n + k]).
   It reports how many (m, k) pairs and (m, n, k) triples the Lean checker visits.

Usage: python3 check.py [N_walk] [N_brute]   (defaults 1000 and 150)
"""
import math
import sys


def is_prime(x):
    if x < 2:
        return False
    i = 2
    while i * i <= x:
        if x % i == 0:
            return False
        i += 1
    return True


def lcm_interval(n, k):
    l = 1
    for j in range(n + 1, n + k + 1):
        l = l * j // math.gcd(l, j)
    return l


def brute(N):
    sols = []
    for m in range(1, N + 1):
        for k in range(1, m + 1):
            L = lcm_interval(m, k)
            for n in range(0, m - k + 1):
                if lcm_interval(n, k) == L:
                    sols.append((m, n, k))
    return sols


def walk(N):
    pairs = triples = passed = 0
    sols = []
    for m in range(1, N + 1):
        k = 1
        while k <= m and not is_prime(m + k):
            L = lcm_interval(m, k)
            pairs += 1
            for n in range(0, m - k + 1):
                triples += 1
                if L % (n + 1) == 0:
                    passed += 1
                    if lcm_interval(n, k) == L:
                        sols.append((m, n, k))
            k += 1
    return pairs, triples, passed, sols


def main():
    nw = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    nb = int(sys.argv[2]) if len(sys.argv) > 2 else 150
    sb = brute(nb)
    print(f"brute force m <= {nb}: solutions {sb}")
    pairs, triples, passed, sw = walk(nw)
    print(f"walk m <= {nw}: (m,k) pairs {pairs}, (m,n,k) triples {triples}, "
          f"n+1 | M(m,k) filter passed {passed}, solutions {sw}")
    # Erdős's examples with different k (allowed by the statement).
    assert lcm_interval(4, 3) == lcm_interval(13, 2) == 210
    assert lcm_interval(3, 4) == lcm_interval(19, 2) == 420
    ok = not sb and not sw
    print("OK" if ok else "COUNTEREXAMPLE FOUND")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
