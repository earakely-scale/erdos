"""Recompute the scores of the saved kernels in kernels/*.json (FLOAT EVIDENCE ONLY, NOT A CERTIFICATE).

The search objective takes the minimum over cells t >= t0. Each cell contributes
(surplus^2 - vf*v)/s^2 for positive surplus and the penalty -1e6*abs(surplus)/s^2 otherwise.
For the saved kernels, values below about -1 signal this penalty. Check each saved score within
1e-3, then evaluate mesh 128. For kernels with t0 > 0, also check the full range at the search
mesh. Report whether every surplus is positive and the minimum squared margin divided by s^2.
If any surplus is nonpositive, also report the squared margin at the minimum surplus and the
optimizer objective, both divided by s^2.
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
        objective, min_surplus, objective_cell, cells = margin(*args, mesh=mesh, detail=True)
        prefix = f"  full range (t0=0), mesh {mesh}"
        surplus_cell = min(cells, key=lambda i: cells[i].surplus)
        margin_cell = min(cells, key=lambda i: cells[i].squared_margin)
        normalized_min_margin = cells[margin_cell].squared_margin / s**2
        if cells[surplus_cell].surplus_positive:
            print(f"{prefix}: positivity passed, min surplus {min_surplus:.2f} at t={surplus_cell / mesh}"
                  f", min squared margin/s^2 {normalized_min_margin:.6f} at t={margin_cell / mesh}")
        else:
            kind = "squared margin" if cells[objective_cell].surplus_positive else "penalty"
            print(f"{prefix}: positivity failed, min surplus {min_surplus:.2f} at t={surplus_cell / mesh}"
                  f", squared margin/s^2 {cells[surplus_cell].squared_margin / s**2:.6f} there"
                  f" (min {normalized_min_margin:.6f} at t={margin_cell / mesh})"
                  f", optimizer {kind}/s^2 {objective / s**2:.6f} at t={objective_cell / mesh}")
        first = None
        for j in range(int(round(8 * t0)) + 1):
            mj, surplus, _ = margin(*args, mesh=mesh, t0=j / 8)
            if surplus > 0 and mj >= 0:
                first = j / 8
                break
        print(f"  smallest skip in steps of 1/8 with score >= 0: t0' = {first}")
print("all saved scores reproduced within 1e-3:", ok)
sys.exit(0 if ok else 1)
