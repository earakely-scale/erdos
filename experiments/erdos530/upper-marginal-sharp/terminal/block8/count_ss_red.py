"""Stable-set counts of each open atom in an atoms JSON, before and after ../reach2_close/chain_reduce.reduce (a lower
bound on the vertex count any complete DD of HSTAB must output, since every stable set is a vertex).
Usage: python3 -B count_ss_red.py ATOMS.json"""
import json, sys
from functools import lru_cache
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "reach2_close"))
import chain_reduce


def count(S, E):
    idx = {v: i for i, v in enumerate(sorted(S))}; nb = [0] * len(S)
    for a, b in E: nb[idx[a]] |= 1 << idx[b]; nb[idx[b]] |= 1 << idx[a]

    @lru_cache(None)
    def c(m):
        if not m: return 1
        v = (m & -m).bit_length() - 1
        return c(m & ~(1 << v)) + c(m & ~(1 << v) & ~nb[v])
    return c((1 << len(S)) - 1)


for i, G in enumerate(json.load(open(sys.argv[1]))):
    S, E = chain_reduce.reduce(G["sites"], [tuple(e) for e in G["edges"]])
    print(f"atom {i}: {G['n']}/{G['m']} stable sets {count(G['sites'], G['edges'])}; "
          f"chain-reduced {len(S)}/{len(E)} stable sets {count(S, E)}", flush=True)
