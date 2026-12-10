#!/usr/bin/env python3
"""Build end-cluster configurations of the counting relaxation (R) of the terminal step
(NOTES.md, Section 2) and write them as exact integer JSON files.

Seed density f: a damped fixed-point iteration f <- normalise(1 - A_f) on n cells
(float, exploration only).  Outsiders: all mass in cell 0.  The float profile is
rounded to integers F_i/D, and the outsider mass is then the exact largest value the
constraints allow, computed with Python integers.  check_relax.py re-verifies every
file independently.
"""
import json, sys
import numpy as np

N_CELLS = 200
D = 10**6
LAM = 0.02
ITERS = 6000


def profile(x, n=N_CELLS):
    h = 1.0 / n
    def A_of(f):
        F = np.fft.rfft(np.concatenate([f, np.zeros(n)]))
        return np.fft.irfft(F * np.conj(F), 2 * n)[:n] * h
    def G_of(f):
        A = A_of(f)
        r = np.empty(n)
        r[0] = (1 - A[0]) / max(f[0], 1e-15)
        r[1:] = 2 * (1 - A[1:]) / np.maximum(f[1:], 1e-15)
        return r.min() if A.max() <= 1 else -1.0
    f = np.full(n, x)
    best = (-1.0, f)
    for _ in range(ITERS):
        A = A_of(f)
        tgt = 2 * (1 - A); tgt[0] = 1 - A[0]
        tgt = np.maximum(tgt, 0)
        tgt *= x / (tgt.sum() * h)
        f = (1 - LAM) * f + LAM * tgt
        G = G_of(f)
        if G > best[0]:
            best = (G, f.copy())
    return best[1]


def exact_cluster(F, cap, n=N_CELLS):
    """Largest integer Gamma with g = (Gamma/D) on cell 0 satisfying C <= cap (1-A)."""
    S = [sum(F[i] * F[i + k] for i in range(n - k)) for k in range(n)]
    nD2 = n * D * D
    assert max(S) <= nD2
    best = None
    for k in range(n):
        coef = 2 * F[0] if k == 0 else F[k]
        if coef == 0:
            continue
        v = cap * (nD2 - S[k]) // coef
        best = v if best is None else min(best, v)
    return best


if __name__ == "__main__":
    xs = [float(a) for a in sys.argv[1:]] or [0.86, 0.88, 0.882]
    for x in xs:
        f = profile(x)
        F = [int(round(v * D)) for v in f]
        for cap, tag in ((2, "R"),):
            gam = exact_cluster(F, cap)
            g = [gam] + [0] * (N_CELLS - 1)
            name = f"cluster-{tag}-x{x}.json"
            json.dump({"n": N_CELLS, "den": D, "cap": cap, "F": F, "G": g},
                      open(name, "w"))
            print(name, "t =", gam / (N_CELLS * D), "x =", sum(F) / (N_CELLS * D))
