"""MOBTERM_LK47: exact recount of the two best cap-5 states found in the P9bq search (k = 11 Möbius core, T4 = 1600).
Run python3 -IB mobterm_lk47.py.

A state is an edge set S on X = V(G); H = G[X] + S.  The states are read from mobterm_lk47_S181.txt and mobterm_lk47_S200.txt
(lines "a b", a < b, sorted), and their sha256 is asserted.  No search or solver runs here.  Imports mobterm_lk3,
mobterm_lk8, mobterm_lk15 and mobterm_lk19 unchanged.  For each state the script asserts that S consists of distinct pairs of
X, is disjoint from G[X] and has deg_S(v) <= 5 - deg_G(v) for every site v.  Then it counts loads twice:
  Count 1 (pool): it rebuilds LK15's pool of G[X]-edge-free four-sets, drops the four-sets that contain a pair of S, and
    recounts the load of each of LK19's 4,639 rows.
  Count 2 (from scratch): it recomputes the H-edge-free four-sets through each of the 5,490 heavy pairs with
    mobterm_lk8.edge_free_pool (adjacency = H), asserts that both counts agree on every row, and recounts a sample with
    mobterm_lk3.edge_free_pair_load.
A pair that is not heavy lies in fewer than T4 = 1600 additive four-sets on X at all.  So for T >= T4 every pair that can have
load >= T is one of the 5,490 heavy pairs, and max load + 1 over those is the least T >= T4 with all loads < T.
"""
import hashlib
import resource
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))   # python3 -I leaves the script folder off sys.path
import numpy as np

import mobterm_lk3
import mobterm_lk8
import mobterm_lk15
import mobterm_lk19

CAP = 5
STATES = (
    ("mobterm_lk47_S181.txt", "20eb214bbca19df00469a89daf984aa25e80a3c391b307793eaff03a6320e3fb"),
    ("mobterm_lk47_S200.txt", "e7a5df8696ffd2b438c340344cccf78860cfe0ce2bdcc97b29221ab14897de82"),
)


def read_state(name, sha, X, E, degG):
    data = (HERE / name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    S = [tuple(map(int, line.split())) for line in data.decode().splitlines()]
    assert all(len(p) == 2 and p[0] < p[1] and p[0] in X and p[1] in X for p in S)
    assert S == sorted(set(S))
    assert not {frozenset(p) for p in S} & E
    degS = Counter(v for p in S for v in p)
    assert all(degS[v] <= CAP - degG[v] for v in X)
    return S, degS


def recount(sites, H, cand, cand_v):
    """Count 2: loads of all heavy pairs, from scratch, with a sample recounted by a second routine."""
    pool, q2, through, pos, lo = mobterm_lk8.edge_free_pool(sites, H, cand)
    load = [len(t) for t in through]
    sample = sorted(set(range(0, len(cand_v), len(cand_v) // 40)) | {int(np.argmax(load))})
    for k in sample:
        assert load[k] == mobterm_lk3.edge_free_pair_load(sites, H, *cand_v[k])
    return load, len(sample)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    start = time.time()
    sites, D, E, T4, cand_v = mobterm_lk15.setup()
    n = len(sites)
    X = set(sites)
    idx = {v: i for i, v in enumerate(sites)}
    degG = Counter(v for e in E for v in e)
    states = [(name, sha) + read_state(name, sha, X, E, degG) for name, sha in STATES]
    cand, npool, quads = mobterm_lk15.build_pool(sites, E, cand_v)
    pairs, L, ex, A, ncand, maxload = mobterm_lk19.system(sites, E, T4, cand, quads)
    del A
    assert len(L) == 4639 and int(ex.sum()) == 729150
    print(f"{n} sites, G[X] has {len(E)} edges, T4 = {T4}, pool {npool} four-sets, {len(L)} rows with total excess "
          f"{int(ex.sum())} at S = empty, {len(cand_v)} heavy pairs", flush=True)
    count1 = []
    for name, sha, S, degS in states:
        inS = np.zeros((n, n), dtype=bool)
        for a, b in S:
            inS[idx[a], idx[b]] = inS[idx[b], idx[a]] = True
        hit = np.zeros(len(quads), dtype=bool)
        for x in range(4):
            for y in range(x + 1, 4):
                hit |= inS[quads[:, x], quads[:, y]]
        live = quads[~hit]
        load = np.zeros(len(pairs), dtype=np.int64)
        for x in range(4):
            for y in range(x + 1, 4):
                load += np.bincount(np.searchsorted(pairs, live[:, x] * n + live[:, y]), minlength=len(pairs))
        rows = {(int(pairs[r] // n), int(pairs[r] % n)): int(load[r]) for r in L}
        count1.append((rows, int(hit.sum())))
        del hit, live, load
    del quads
    for (name, sha, S, degS), (rows, nhit) in zip(states, count1):
        assert len(rows) == 4639
        deg = Counter(degG)
        deg.update(degS)
        print(f"\nState {name}, sha256 {sha}", flush=True)
        print(f"  S has {len(S)} edges, disjoint from G[X]; deg_S(v) <= {CAP} - deg_G(v) at every site; H = G[X] + S has "
              f"{len(E) + len(S)} edges, max degree {max(deg.values())}, "
              f"{sum(deg[v] == CAP for v in sites)} sites at degree {CAP}", flush=True)
        loaded = [l for l in rows.values() if l >= T4]
        print(f"  count 1: S meets {nhit} pool four-sets; loaded rows {len(loaded)}, excess "
              f"{sum(l - T4 + 1 for l in loaded)}, max row load {max(rows.values())}", flush=True)
        H = E | {frozenset(p) for p in S}
        assert len(H) == len(E) + len(S)
        load2, nsample = recount(sites, H, cand, cand_v)
        assert len(load2) == len(cand_v) == 5490
        seen = {}
        for p, l in zip(cand, load2):
            if p in rows:
                assert rows[p] == l
                seen[p] = l
        assert len(seen) == len(rows)
        # the pairs loaded at T4 are all rows, so the excess over all heavy pairs is the excess over the rows
        assert sum(l >= T4 for l in load2) == len(loaded)
        top = max(load2)
        assert top >= T4
        print(f"  count 2: all {len(cand_v)} heavy pairs recounted from scratch; agrees with count 1 on all {len(seen)} rows; "
              f"{nsample} recounted with mobterm_lk3.edge_free_pair_load", flush=True)
        print(f"  max load over all pairs of X: {top}; least T >= {T4} with every load < T: {top + 1}", flush=True)
    print(f"\nNeither state is valid at T4 = {T4}; cap {CAP} at T4 = {T4} stays open", flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
