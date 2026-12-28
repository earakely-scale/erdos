"""MOBTERM_LK47 development tool: write LK15's pool and LK19's rows as the .bin files mobterm_lk47_anneal.cpp reads.
Run python3 -IB mobterm_lk47_dump.py OUTDIR.  NOT part of the check.
"""
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))   # python3 -I leaves the script folder off sys.path
OUT = Path(sys.argv.pop(1))      # taken off sys.argv first: mobterm_lk4 parses it on import
import numpy as np

import mobterm_lk15


def main():
    out = OUT
    sites, D, E, T4, cand_v = mobterm_lk15.setup()
    n = len(sites)
    cand, npool, quads = mobterm_lk15.build_pool(sites, E, cand_v)
    codes = np.stack([quads[:, x] * n + quads[:, y] for x in range(4) for y in range(x + 1, 4)], axis=1)
    pairs, inv = np.unique(codes, return_inverse=True)
    inv = inv.reshape(codes.shape)
    load = np.bincount(inv.ravel(), minlength=len(pairs))
    row = np.isin(pairs, [i * n + j for i, j in cand]) & (load >= T4)
    deg = Counter(v for e in E for v in e)
    np.array([n, len(pairs), len(quads), T4], dtype=np.int64).tofile(out / "hdr.bin")
    inv.astype(np.int32).tofile(out / "inv.bin")
    pairs.astype(np.int64).tofile(out / "pairs.bin")
    row.astype(np.int8).tofile(out / "row.bin")
    np.array([deg[v] for v in sites], dtype=np.int32).tofile(out / "deg.bin")
    np.array(sites, dtype=np.int64).tofile(out / "sites.bin")
    print(f"{int(row.sum())} rows, excess {int((load[row] - T4 + 1).sum())}")


if __name__ == "__main__":
    main()
