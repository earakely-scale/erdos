"""Recompute the scores of the saved kernels in kernels/*.json (FLOAT EVIDENCE ONLY, NOT A CERTIFICATE).

For each kernel: the score min_{cells t >= t0} (surplus^2 - vf*v)/s^2 at the search mesh (must
equal the saved score within 1e-3), the same at mesh 128, the full-range score (t0 = 0) with its
worst cell, and the smallest skip t0' in steps of 1/8 (up to the saved t0) at which the score is
still >= 0, i.e. how close to the end of [M] (in units of tau*M) the kernel stops working.

Usage: python3 -B verify_kernels.py [kernels/*.json ...]
"""
import glob
import json
import sys

import numpy as np

from rowfloat import margin

paths = sys.argv[1:] or sorted(glob.glob("kernels/*.json"))
ok = True
for p in paths:
    k = json.load(open(p))
    R, t0, mesh, s = k["R"], k["t0"], k["mesh"], k["s"]
    args = (R, s, np.array(k["betas"]), np.array(k["lengths"]), np.array(k["weights"]), np.array(k["ramps"]))
    m, sur, cell = margin(*args, mesh=mesh, t0=t0)
    score = m / s**2
    m128, sur128, cell128 = margin(*args, mesh=128, t0=t0)
    mf, surf, cellf = margin(*args, mesh=mesh, t0=0.0)
    close = abs(score - k["score"]) <= 1e-3
    ok &= close
    print(f"{p}: R={R} t0={t0} tents={k['tents']} seed={k['seed']}")
    print(f"  mesh {mesh}: score {score:.6f} (saved {k['score']:.6f}, |diff| {abs(score - k['score']):.1e}"
          f" {'OK' if close else 'MISMATCH'}), worst cell t={cell / mesh}, min surplus {sur:.4g}")
    print(f"  mesh 128: score {m128 / s**2:.6f}, worst cell t={cell128 / 128}")
    if t0 > 0:
        print(f"  full range (t0=0), mesh {mesh}: score {mf / s**2:.6f}, worst cell t={cellf / mesh}")
        first = None
        for j in range(int(round(8 * t0)) + 1):
            mj, _, _ = margin(*args, mesh=mesh, t0=j / 8)
            if mj >= 0:
                first = j / 8
                break
        print(f"  smallest skip in steps of 1/8 with score >= 0: t0' = {first}")
print("all saved scores reproduced within 1e-3:", ok)
sys.exit(0 if ok else 1)
