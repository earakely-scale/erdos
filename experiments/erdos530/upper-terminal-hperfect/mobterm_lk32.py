"""MOBTERM_LK32 (Erdős #530, BOUND P9bs, t-632949ffca): tau_nhp(F) <= 66 for the L = 10 final graph F of
MOBTERM_LK20/LK24/LK30 (X = ep2.embed_mobius(11,11,9,5,5,30,5)), answering MOBTERM_LK30 section 3 [open]
(a T not inside LK24's T).

  1. F is rebuilt by mobterm_lk16.replay_full (unchanged) and checked against its counts 2403/3077.
  2. T = LK30's T (67 sites) with the two sites 12505, 13078 put back and the one site 11932 added
     (a 2-for-1 exchange).  11932 is not in T_LK24 (asserted), so T is not inside LK24's T.
  3. [exact computation] Every block of F - T is split along clique cutsets (mobterm_lk24.split, unchanged)
     into pieces certified by mobterm_lk24.certify (clique / bipartite / series-parallel / almost bipartite)
     or by LK30's exact class (HSTAB = STAB by exact double description, mobterm_lk30.certify30, unchanged).
     [paper proof] as in MOBTERM_LK24 section 1 / MOBTERM_LK30 section 1  =>  tau_nhp(F) <= |T| = 66.
  4. [exact computation] Control: without 11932 (i.e. T - {11932}, 65 sites) a piece stays uncertified, and
     it has an exact fractional HSTAB vertex (mobterm_lk30.check_fractional_vertex), so 11932 is needed.
No LP/MILP solver is used.  Imports (mobterm_lk30, lk24, lk16, lk8, lk9 and their helpers) are unchanged.
Run: python3 -IB mobterm_lk32.py > mobterm_lk32.log (timing on stderr).
"""
import resource
import sys
import time
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk30 as lk30     # noqa: E402
import mobterm_lk24 as lk24     # noqa: E402
import mobterm_lk16 as lk16     # noqa: E402
import mobterm_lk8 as lk8       # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled (no -O)")

PUT_BACK = [12505, 13078]
ADD = [11932]
T = sorted((set(lk30.T) - set(PUT_BACK)) | set(ADD))


def main():
    t0 = time.time()
    lk30.controls()
    sites, D, E = lk8.core()
    events, U, Efin, info = lk16.replay_full(sites, E)
    U = set(U)
    assert len(U) == 2403 and len(Efin) == 3077
    nb = defaultdict(set)
    for e in Efin:
        a, b = tuple(e)
        nb[a].add(b); nb[b].add(a)
    print(f"F (mobterm_lk16.replay_full, L = 10): |U∩X| = {len(U)}, |E(F)| = {len(Efin)}")
    print(f"   [{time.time() - t0:.0f} s] rebuilt F", file=sys.stderr, flush=True)

    TT = set(T)
    assert set(PUT_BACK) <= set(lk30.T) and not set(ADD) & set(lk30.T)
    assert len(TT) == 66 and TT <= U and not TT <= set(lk24.T)
    assert set(ADD) - set(lk24.T) == set(ADD)
    stats = []
    nblocks, cuts, kinds, bad = lk30.decompose(U, nb, TT, stats)
    assert not bad, "uncertified piece"
    print(f"2. |T| = {len(TT)} = |T_LK30| - {len(PUT_BACK)} + {len(ADD)}; put back {PUT_BACK}, added {ADD} "
          f"(not in T_LK24); |T ∩ T_LK24| = {len(TT & set(lk24.T))}")
    print(f"3. F - T has {nblocks} blocks; clique cutsets used: {sorted(cuts.items())} (size: count)")
    print(f"   certified pieces: {sorted(kinds.items())}")
    print(f"   exact-class pieces (vertices, edges, HSTAB vertices = stable sets): {sorted(stats)}")
    print(f"   => F - T is h-perfect and tau_nhp(F) <= {len(TT)}   [exact computation + paper proof]")
    print(f"   T = {sorted(TT)}")
    print(f"   [{time.time() - t0:.0f} s] certified F - T", file=sys.stderr, flush=True)

    _, _, _, bad = lk30.decompose(U, nb, TT - set(ADD), [])
    small = [P for P in bad if len({x for e in P for x in e}) <= lk30.EXACT_MAX]
    assert bad and small
    P = min(small, key=len)
    ok, y = lk30.hperfect_exact(P)
    assert not ok
    x = lk30.check_fractional_vertex(P, y)
    frac = {s: str(c) for s, c in sorted(x.items()) if c != 0}
    print(f"4. control: F - (T - {ADD}) has uncertified pieces of sizes "
          f"{sorted(len({a for e in Q for a in e}) for Q in bad)}; the {len(x)}-vertex piece has the HSTAB vertex "
          f"{frac} (others 0) => not h-perfect, so the added site is needed")
    print(f"SUMMARY: 9 <= tau_nhp(F) <= {len(TT)}  (MOBTERM_LK30: <= 67; lower bound 9 from MOBTERM_LK23)")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - t0:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
