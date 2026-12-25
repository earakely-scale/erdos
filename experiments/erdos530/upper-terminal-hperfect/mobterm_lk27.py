"""MOBTERM_LK27 (Erdős #530, BOUND P9bm, t-3d1f8b4212): tau_nhp(F) >= 12 for the L = 10 final graph F of
MOBTERM_LK16/LK20, by new certified atoms that avoid MOBTERM_LK23's size-9 hitting set, plus LK23's branch-and-bound.

  1. F is rebuilt by mobterm_lk16.replay_full (unchanged), as MOBTERM_LK20 does, and checked against its counts.
  2. [exact computation] NEW_ATOMS: hard-coded vertex sets A in U; for each, F[A] is certified not h-perfect by
     mobterm_lk7.certify_exact (rational x checked by census.check_point, w = 1, w.x > alpha).  They were found by
     a ball search in F - S' for minimum hitting sets S' of the growing family (search code outside the check).
  3. [paper proof, LK20 section 2] every T with F - T h-perfect meets every atom of ATOMS (LK20, imported) and
     NEW_ATOMS, so tau_nhp(F) >= h, the hitting number of the union family.
  4. [exact computation] mobterm_lk23.BB (imported unchanged; soundness argued in MOBTERM_LK23 section 2) refutes
     a hitting set of size <= K_REFUTE; an explicit hitting set of size K_REFUTE + 1 is found and checked.
No LP/MILP solver is in the check path of the bound except inside certify_exact, which only proposes x (the
certificate is the exact rational check by census.check_point), exactly as in LK20.
Run: python3 -IB mobterm_lk27.py > mobterm_lk27.log (timing on stderr).
"""
import resource
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk16 as lk16     # noqa: E402
import mobterm_lk7 as lk7       # noqa: E402
import mobterm_lk8 as lk8       # noqa: E402
import mobterm_lk20 as lk20     # noqa: E402
import mobterm_lk23 as lk23     # noqa: E402

assert __debug__, "run without -O"

S_LK23 = [12314, 13642, 13660, 14233, 14624, 15543, 16307, 17489, 20127]
K_REFUTE = 11
NEW_ATOMS = [
    [14024, 14597, 14788, 14979, 15361, 15743],
    [14215, 14788, 14979, 15361, 15743, 15934],
    [18026, 18408, 18981, 19172, 19554, 19745],
    [18217, 18408, 18599, 18981, 19363, 19936],
    [12323, 12705, 12896, 13278, 13469, 13660, 13851, 14042],
    [13633, 14015, 14206, 14588, 14779, 14970, 15161, 15352],
    [16307, 16498, 16880, 18599, 18981, 19363, 19554, 19745],
    [16307, 16498, 18217, 18599, 18981, 19363, 19554, 19745],
    [16498, 16689, 17071, 17453, 18026, 18217, 18408, 18790],
    [12887, 13078, 13269, 13460, 13651, 14033, 14224, 14606, 15179],
    [12514, 12705, 13087, 13278, 13660, 13851, 14042, 14233, 14997, 15570],
    [13633, 13824, 14206, 14397, 14779, 14970, 15161, 15352, 15925, 16116],
    [14051, 14433, 14624, 14815, 15006, 15197, 15579, 15770, 16152, 16343],
    [14051, 14433, 14624, 15006, 15197, 15388, 15579, 15770, 17107, 17298],
    [14242, 14433, 14815, 15006, 15197, 15388, 15579, 15961, 16534, 16725],
    [14242, 14624, 14815, 15006, 15197, 15388, 15770, 15961, 16343, 16534],
    [15579, 15961, 16152, 16534, 16725, 16916, 17107, 17298, 18826, 19017],
    [15925, 16116, 16498, 16880, 17453, 17644, 18026, 18217, 19745, 19936],
    [16343, 16534, 16916, 17298, 17489, 17680, 17871, 18062, 19399, 19590],
    [17071, 17453, 18026, 18217, 18408, 18790, 18981, 19554, 19745, 19936],
    [17071, 17644, 18026, 18217, 18408, 18790, 18981, 19554, 19745, 19936],
    [11932, 12123, 12505, 12887, 13078, 13269, 13460, 13651, 14033, 14224, 14606],
    [12305, 12496, 12878, 13069, 13260, 13451, 13642, 14024, 14215, 14597, 14788],
    [12323, 12514, 12896, 13087, 13278, 13469, 13660, 14042, 14233, 14615, 16907, 17098],
    [13087, 13278, 13660, 13851, 14233, 14615, 14806, 14997, 15570, 15952, 18053, 18244],
    [14015, 14397, 14588, 14779, 14970, 15161, 15543, 15734, 16689, 16880, 20127, 20318],
    [14242, 14433, 14815, 15197, 15388, 15579, 15770, 15961, 16343, 16534, 17107, 17298],
    [14242, 14433, 14815, 15197, 15388, 15579, 15770, 15961, 16534, 16725, 17107, 17298],
    [14242, 14624, 14815, 15197, 15388, 15579, 15770, 15961, 16343, 16534, 16916, 17298],
    [16343, 16534, 16916, 17107, 17489, 17680, 17871, 18062, 18826, 19017, 19399, 19590],
    [16534, 16916, 17107, 17489, 17680, 17871, 18062, 18253, 18635, 19017, 19399, 19781],
    [11741, 11932, 12123, 12505, 12887, 13078, 13269, 13460, 13651, 14033, 14224, 14606, 15179],
    [12305, 12496, 12687, 12878, 13069, 13451, 13833, 14024, 14215, 14597, 14788, 15361, 15743],
    [12305, 12496, 12687, 12878, 13260, 13451, 13833, 14024, 14597, 14788, 14979, 15361, 15743],
    [12305, 12496, 12878, 13069, 13260, 13451, 13642, 14024, 14215, 14597, 14788, 15361, 15743],
    [12305, 12496, 12878, 13069, 13260, 13451, 13642, 14024, 14215, 14597, 14788, 15743, 15934],
    [12496, 12687, 13069, 13260, 13642, 13833, 14024, 14215, 14597, 14788, 14979, 15361, 15934],
    [12496, 12878, 13069, 13451, 13642, 13833, 14024, 14215, 14597, 14788, 14979, 15361, 15934],
    [17071, 17262, 18217, 18408, 18790, 18981, 19363, 19554, 19745, 19936, 20127, 20318, 20509],
    [12323, 12514, 12705, 12896, 13087, 13469, 13851, 14042, 14615, 14806, 18053, 18244, 21491, 21682],
    [12323, 12514, 12896, 13087, 13278, 13469, 13660, 14042, 14615, 14806, 15570, 15761, 18053, 18244],
    [12323, 12705, 12896, 13087, 13278, 13469, 13851, 14042, 14615, 14806, 15570, 15761, 18053, 18244],
    [15006, 15197, 15770, 15961, 16343, 16534, 16725, 16916, 17107, 17489, 17871, 18062, 19590, 19781],
    [15579, 15961, 16343, 16534, 16916, 17298, 17489, 17680, 17871, 18062, 18635, 18826, 19208, 19399],
    [15734, 15925, 16307, 16498, 16880, 17262, 17453, 17644, 18599, 18790, 20509, 20700, 20891, 21082],
    [12323, 12514, 12705, 12896, 13087, 13469, 13851, 14042, 14233, 14615, 14806, 15570, 15761, 18053, 18244],
    [12514, 12705, 12896, 13087, 13278, 13660, 13851, 14233, 14615, 14806, 14997, 15570, 15952, 18053, 18244],
    [14051, 14433, 14624, 15006, 15197, 15388, 15579, 15770, 15961, 16152, 16343, 16534, 16916, 17680, 17871],
    [16498, 16689, 17071, 17262, 17453, 18408, 18790, 18981, 19172, 19745, 19936, 20127, 20318, 20509, 20700],
    [12323, 12705, 12896, 13087, 13278, 13469, 13851, 14042, 14615, 14806, 16907, 17098, 18053, 18244, 21491, 21682],
    [14015, 14206, 14588, 14779, 15161, 15352, 15543, 15734, 15925, 16307, 16689, 16880, 17453, 17644, 18408, 18790],
    [14206, 14588, 14779, 15161, 15352, 15543, 15734, 15925, 16307, 16689, 17262, 17453, 18599, 18790, 20318, 20509],
    [15734, 15925, 16307, 16498, 16880, 17453, 17644, 18408, 18599, 18790, 20127, 20318, 20509, 20700, 20891, 21082],
    [14242, 14624, 14815, 15197, 15388, 15579, 15770, 15961, 16152, 16343, 16534, 16725, 17107, 17489, 17680, 18444, 18826],
    [14051, 14242, 14624, 14815, 15006, 15197, 15579, 15770, 15961, 16152, 16343, 16534, 16725, 16916, 17107, 17489, 18062, 18253],
    [14624, 15006, 15197, 15579, 15770, 15961, 16152, 16343, 16534, 16725, 16916, 17107, 17489, 17871, 18062, 18635, 18826, 20354, 20545],
]


def main():
    t0 = time.time()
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

    old = [frozenset(A) for A in lk20.ATOMS]
    new = [frozenset(A) for A in NEW_ATOMS]
    assert len(set(new)) == len(new) and not (set(new) & set(old))
    sizes = Counter()
    for A in new:
        assert A <= U
        got = lk7.certify_exact(A, nb)
        assert got is not None
        (wv, al), x = got
        assert wv > al
        sizes[(len(A), str(wv), al)] += 1
    avoid = sum(1 for A in new if not A & set(S_LK23))
    print(f"2. {len(new)} new vertex sets A in U, each with F[A] certified not h-perfect (mobterm_lk7.certify_exact: "
          f"census.check_point, w = 1, rational x, w.x > alpha); (size, w.x, alpha): {sorted(sizes.items())}")
    print(f"   {avoid} of them avoid LK23's hitting set S = {S_LK23}")
    print(f"   [{time.time() - t0:.0f} s] certified new atoms", file=sys.stderr, flush=True)

    fam = old + new
    V = sorted({v for A in fam for v in A})
    bit = {v: 1 << i for i, v in enumerate(V)}
    masks = [sum(bit[v] for v in A) for A in fam]
    print(f"3. family: {len(old)} LK20 atoms (imported) + {len(new)} new = {len(fam)} atoms, union {len(V)} vertices")
    bb = lk23.BB(masks)
    assert bb.run(masks, 0, K_REFUTE, []) is None
    print(f"4. mobterm_lk23.BB: no hitting set of size <= {K_REFUTE}  (nodes {bb.nodes}, pruned empty "
          f"{bb.prune_empty}, pruned packing {bb.prune_pack})")
    print(f"   [{time.time() - t0:.0f} s] refuted k = {K_REFUTE}", file=sys.stderr, flush=True)
    bb = lk23.BB(masks)
    got = bb.run(masks, 0, K_REFUTE + 1, [])
    assert got is not None
    inv = {b: v for v, b in bit.items()}
    S = sorted(inv[b] for b in got)
    assert len(set(S)) == K_REFUTE + 1 and all(set(A) & set(S) for A in fam)
    print(f"   k = {K_REFUTE + 1}: hitting set found (nodes {bb.nodes}) and checked to meet all {len(fam)} atoms: S = {S}")
    print(f"   => the hitting number of the {len(fam)}-atom family is exactly {K_REFUTE + 1}   [exact computation]")
    print(f"   => tau_nhp(F) >= {K_REFUTE + 1}   [exact computation + paper proof]  (LK23: 9 <= tau_nhp(F) <= 90)")
    print(f"SUMMARY: {K_REFUTE + 1} <= tau_nhp(F) <= 90")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - t0:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
