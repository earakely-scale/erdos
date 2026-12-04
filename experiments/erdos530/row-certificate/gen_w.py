# solve witnesses for all 1891 cells (float active-set solver in solver.py), save rounded charges (units 2^-20)
import sys, time, importlib.util, numpy as np
spec = importlib.util.spec_from_file_location("vi", "solver.py")
vi = importlib.util.module_from_spec(spec); spec.loader.exec_module(vi)
row = vi.Row(135)
n = row.n; cells = 1891; batch = 48
A = np.zeros((n, cells), dtype=np.int32)
t0 = time.time()
for lo in range(0, cells, batch):
    idx = list(range(lo, min(cells, lo + batch)))
    Zi = np.stack([row.ordinates(i) for i in idx], axis=1)
    a = row.witnesses(Zi.astype(float) / vi.ZS)
    A[:, idx] = np.rint(a * vi.AS).astype(np.int32)
    print(lo, f"{time.time()-t0:.0f}s", "min", int(A[:, idx].min()), "max", int(A[:, idx].max()), flush=True)
    np.save("A_all.npy", A)
print("done", flush=True)
