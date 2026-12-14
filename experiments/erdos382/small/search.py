"""Sieve search for Erdős #382 parts.ii windows (computation only, not Lean-checked).

Usage: python3 -I experiments/erdos382/small/search.py N   (needs numpy; N = 60000000 takes
about 70 s and writes the output recorded in search_60M.log).

For every prime p with p² ≤ N and every multiple m ≤ N of p² whose largest prime factor is p,
it extends [u, v] around m while the neighbours have largest prime factor ≤ p, and prints the
20 longest windows (v - u, u, v, m, p) with v - u ≥ 5. Each such window satisfies FC's
LargestPrimeRepeated u v (p is the largest prime of the product and p² | m).
"""
import sys, numpy as np
N = int(sys.argv[1])
lp = np.zeros(N+1, dtype=np.int32)
# largest prime factor sieve
is_p = np.ones(N+1, dtype=bool); is_p[:2] = False
for i in range(2, int(N**0.5)+1):
    if is_p[i]: is_p[i*i::i] = False
primes = np.nonzero(is_p)[0]
for p in primes:
    lp[p::p] = p
print("sieved", flush=True)
res = []
for p in primes:
    p = int(p)
    if p*p > N: break
    for m in range(p*p, N+1, p*p):
        if lp[m] != p: continue
        u = m
        while u-1 >= 2 and lp[u-1] <= p: u -= 1
        v = m
        while v+1 <= N and lp[v+1] <= p: v += 1
        if v-u >= 5: res.append((v-u, u, v, m, p))
res.sort(reverse=True)
for r in res[:20]: print(r, flush=True)
