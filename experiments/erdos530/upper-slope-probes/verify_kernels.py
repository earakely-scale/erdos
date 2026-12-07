"""Recompute the scores of the saved kernels in kernels/*.json (FLOAT EVIDENCE ONLY, NOT A CERTIFICATE).

The search objective takes the minimum over cells t >= t0. Each cell contributes
(surplus^2 - vf*v)/s^2 for positive surplus and the penalty -1e6*abs(surplus)/s^2 otherwise.
For the saved kernels, values below about -1 signal this penalty. Check each saved score within
1e-3, then evaluate mesh 128. For kernels with t0 > 0, also check the full range at the search
mesh. When positivity fails there, report the surplus, squared margin, and optimizer objective.
The smallest skip in steps of 1/8 requires positive surplus and nonnegative squared margin on
every remaining cell.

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
    close = abs(score - k["score"]) <= 1e-3
    ok &= close
    print(f"{p}: R={R} t0={t0} tents={k['tents']} seed={k['seed']}")
    print(f"  mesh {mesh}: score {score:.6f} (saved {k['score']:.6f}, |diff| {abs(score - k['score']):.1e}"
          f" {'OK' if close else 'MISMATCH'}), worst cell t={cell / mesh}, min surplus {sur:.4g}")
    print(f"  mesh 128: score {m128 / s**2:.6f}, worst cell t={cell128 / 128}")
    if t0 > 0:
        mf, surf, cellf, cells = margin(*args, mesh=mesh, detail=True)
        prefix = f"  full range (t0=0), mesh {mesh}"
        if surf > 0:
            print(f"{prefix}: score {mf / s**2:.6f}, worst cell t={cellf / mesh}")
        else:
            surplus_cell = min(cells, key=lambda i: cells[i][0])
            margin_cell = min(cells, key=lambda i: cells[i][1])
            kind = "penalty" if cells[cellf][0] <= 0 else "squared margin"
            print(f"{prefix}: positivity failed, min surplus {surf:.2f} at t={surplus_cell / mesh}"
                  f", squared margin/s^2 {cells[surplus_cell][1] / s**2:.6f} there"
                  f" (min {cells[margin_cell][1] / s**2:.6f} at t={margin_cell / mesh})"
                  f", optimizer {kind}/s^2 {mf / s**2:.6f} at t={cellf / mesh}")
        first = None
        for j in range(int(round(8 * t0)) + 1):
            mj, surplus, _ = margin(*args, mesh=mesh, t0=j / 8)
            if surplus > 0 and mj >= 0:
                first = j / 8
                break
        print(f"  smallest skip in steps of 1/8 with score >= 0: t0' = {first}")
print("all saved scores reproduced within 1e-3:", ok)
sys.exit(0 if ok else 1)
