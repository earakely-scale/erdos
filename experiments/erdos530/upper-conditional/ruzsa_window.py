"""Ruzsa set modulo v=p(p-1), restricted to the window I_M with v = lam*M, 2 < lam < 3.5:
an integer Sidon set with about sqrt(M/v)*m points.  Count free sites (R < M^(1/4)) in the hull."""
import sys, numpy as np
def prim_root(p):
    fac = [q for q in range(2, p) if (p-1) % q == 0 and all(q % r for r in range(2, int(q**.5)+1))]
    return next(g for g in range(2, p) if all(pow(g, (p-1)//q, p) != 1 for q in fac))
for p in map(int, sys.argv[1:]):
    v = p*(p-1); g = prim_root(p)
    T = sorted(next(x for x in range(i, v, p-1) if x % p == pow(g, i, p)) for i in range(p-1))
    for lam in (2.2, 3.0):
        M = int(v/lam); M -= M % 2; m = M**.5
        S = np.array([t for t in T if t < M], dtype=np.int64)
        su = (S[:, None]+S[None, :])
        iu = np.triu_indices(len(S)); assert len(set(su[iu].tolist())) == len(iu[0])
        su = su.ravel(); lo, hi = S.min(), S.max()
        R = np.zeros(hi-lo+1, dtype=np.int64)
        for z in S:
            x = su - z; x = x[(x >= lo) & (x <= hi)] - lo
            R += np.bincount(x, minlength=hi-lo+1)
        notS = np.ones(hi-lo+1, bool); notS[S-lo] = False
        free = int((R[notS] < M**.25).sum())
        print(p, 'lam', lam, 'M', M, '|S|/m', round(len(S)/m, 4), 'k/m', round(np.ceil(0.75/2**.5*m)/m, 4),
              'free', free, 'free/m', round(free/m, 4), flush=True)
