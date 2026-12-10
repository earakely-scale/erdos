"""Lever (b), correlated or position-dependent hosts (exploration, floats).
Host law with |H| concentrated at qbar*M.  The adversary picks a Singer translate S whose survival
rate is q' >= qbar (averaging), matches T outsiders at uniformly random positions to random seeds of S,
so the mean survivors are q'*x + (1-q')*qbar*t.  The method needs kappa > that on the region,
and c^2 = kappa^2/qbar.  Region: corner (1,0), the line x = 1 - t/s for t <= 4/5, the cap
x = 0.842 for t >= 1 (so kappa > 0.842).  Report min c^2 over (qbar <= q')."""
import numpy as np
s = 2880000 / 391819
ts = np.linspace(0, 0.8, 801)
xs = 1 - ts / s
best = (9, None)
for qp in np.linspace(0.80, 1.0, 401):
    for qb in np.linspace(0.70, 1.0, 601):
        if qb > qp + 1e-12:
            continue
        vals = qp * xs + (1 - qp) * qb * ts       # mean survivors per point
        # need kappa > vals at points with x >= kappa, and kappa > 0.842
        lo, hi = 0.842, 1.0
        for _ in range(40):
            k = (lo + hi) / 2
            m = vals[xs >= k].max(initial=-1)
            if m < k: hi = k
            else: lo = k
        c2 = hi * hi / qb
        if c2 < best[0]:
            best = (c2, (qp, qb))
print(f"min c^2 = {best[0]:.6f} (c = {best[0]**0.5:.6f}) at q' = {best[1][0]:.4f}, qbar = {best[1][1]:.4f};"
      f" uniform value 1 - 1/s = {1-1/s:.6f} (c = {(1-1/s)**0.5:.6f})")
