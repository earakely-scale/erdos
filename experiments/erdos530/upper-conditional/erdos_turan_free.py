"""Erdos-Turan sets a_k = 2pk + (k^2 mod p): free sites in the interval hull (alternative 2)."""
import numpy as np
import sys
for p in map(int, sys.argv[1:]):
    S = np.array([2*p*k + (k*k % p) for k in range(p)], dtype=np.int64)
    M = 2*p*p; m = M**0.5
    su = (S[:, None] + S[None, :]).ravel()
    lo, hi = S.min(), S.max()
    R = np.zeros(hi - lo + 1, dtype=np.int64)
    for z in S:
        x = su - z
        x = x[(x >= lo) & (x <= hi)] - lo
        R += np.bincount(x, minlength=hi - lo + 1)
    notS = np.ones(hi - lo + 1, bool); notS[S - lo] = False
    free = int((R[notS] < M**0.25).sum())
    print(p, 'M', M, 'm', round(m, 1), 'k', int(np.ceil(0.75/np.sqrt(2)*m)),
          'hull', hi-lo+1, 'free', free, 'm/5', round(m/5, 1), 'zero-rep', int((R[notS] == 0).sum()), flush=True)
