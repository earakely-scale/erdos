"""MOBTERM_LK20 (Erdős #530, BOUND P9be, t-99952c10d6): certified bounds on nu_nhp(F) and tau_nhp(F) for the
L = 10 final graph F on U∩X of MOBTERM_LK16 (X = ep2.embed_mobius(11,11,9,5,5,30,5)).

  1. F is rebuilt by mobterm_lk16.replay_full (unchanged) and checked against LK16's counts.
  2. [exact computation] ATOMS: 42 hard-coded vertex sets (found by rerunning MOBTERM_LK16 Part W2's search); PACK: hard-coded vertex sets; each lies in U, F[A] is certified not h-perfect by
     mobterm_lk7.certify_exact (rational x checked by census.check_point, w.x > alpha), and they are pairwise
     disjoint.  [paper proof] h-perfection is inherited by induced subgraphs, so every T with F - T h-perfect
     meets every set of ATOMS: nu_nhp(F) >= |PACK| and tau_nhp(F) >= nu_nhp(F).  Y is a rational fractional
     packing of ATOMS (every vertex has load <= 1), so by LP duality tau*_nhp(F) >= sum Y, tau_nhp >= ceil(sum Y).
  3. [exact computation] T: hard-coded vertex set; the script checks that every block (biconnected component)
     of F - T is a single edge, bipartite, or a cycle.  [paper proof] Edges, bipartite graphs and odd cycles are
     h-perfect, and h-perfection is preserved by gluing at a clique of size <= 1 (Chvatal 1975, clique cutsets:
     STAB of a clique-sum is the intersection of the pieces' STABs); so F - T is h-perfect and
     tau_nhp(F) <= |T|.  T_BIP (an odd cycle transversal, T is a subset of it) is also checked: F - T_BIP is bipartite.
The sets were found by search code that is not part of this check (MILP / greedy; see MOBTERM_LK20.md sections 2-3).
Imports (mobterm_lk16, mobterm_lk8, mobterm_lk7, mobterm_lk9 and their helpers) are unchanged.
Run: python3 -IB mobterm_lk20.py > mobterm_lk20.log (timing on stderr).
"""
import resource
from fractions import Fraction
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk16 as lk16     # noqa: E402
import mobterm_lk7 as lk7       # noqa: E402
import mobterm_lk8 as lk8       # noqa: E402
import mobterm_lk9 as lk9       # noqa: E402

assert __debug__, "run without -O"

ATOMS = [
    [14233, 14615, 14997, 15570, 15761, 15952],
    [14233, 14806, 14997, 15570, 15761, 15952],
    [13087, 13278, 13660, 14042, 14806, 14997, 15570, 15761],
    [13642, 13833, 14215, 14597, 14979, 15361, 15743, 15934],
    [13642, 14024, 14215, 14597, 14979, 15361, 15743, 15934],
    [15543, 15734, 16307, 16689, 17071, 17262, 17453, 18026],
    [16307, 16689, 17071, 17262, 17644, 18026, 18408, 18790],
    [14242, 14624, 14815, 15197, 15388, 15579, 15770, 15961, 17107, 17298],
    [16343, 16725, 16916, 17298, 17489, 17680, 17871, 18062, 19399, 19590],
    [16689, 17262, 17453, 18026, 18217, 18408, 18981, 19172, 19936, 20127],
    [16880, 17453, 17644, 18217, 18408, 18599, 19172, 19363, 20127, 20318],
    [17262, 17453, 18026, 18408, 18599, 18790, 20127, 20318, 20509, 20700],
    [12314, 12505, 12887, 13078, 13269, 13460, 13651, 14033, 14224, 14606, 15179],
    [12314, 12696, 12887, 13078, 13269, 13460, 13651, 14033, 14224, 14606, 15179],
    [12323, 12705, 12896, 13278, 13469, 13660, 13851, 14042, 14615, 14997, 16907, 17098],
    [14051, 14242, 14624, 15006, 15197, 15388, 15579, 15770, 16152, 16343, 16725, 16916],
    [14051, 14433, 14624, 15006, 15197, 15388, 15579, 15770, 16152, 16343, 16916, 17107],
    [14242, 14624, 14815, 15197, 15388, 15579, 15770, 15961, 16534, 16725, 17107, 17298],
    [15197, 15388, 15770, 15961, 16343, 16534, 16725, 16916, 17298, 17489, 17871, 18062],
    [11741, 11932, 12314, 12505, 12887, 13078, 13269, 13460, 13651, 14033, 14224, 14606, 15179],
    [11932, 12123, 12314, 12696, 12887, 13078, 13269, 13460, 13651, 14033, 14224, 14606, 15179],
    [12305, 12496, 12878, 13069, 13451, 13642, 13833, 14024, 14215, 14597, 14788, 15361, 15743],
    [12305, 12687, 12878, 13260, 13451, 13642, 13833, 14024, 14215, 14788, 14979, 15361, 15743],
    [12496, 12687, 13069, 13260, 13642, 13833, 14024, 14215, 14597, 14788, 14979, 15743, 15934],
    [12496, 12878, 13069, 13451, 13642, 13833, 14024, 14215, 14597, 14979, 15361, 15743, 15934],
    [12323, 12514, 12896, 13087, 13469, 13660, 13851, 14042, 14615, 14806, 15570, 15761, 18053, 18244],
    [12323, 12705, 12896, 13278, 13469, 13660, 13851, 14042, 14615, 14806, 15570, 15761, 18053, 18244],
    [12514, 12705, 12896, 13087, 13278, 13660, 13851, 14042, 14233, 14806, 14997, 15570, 15761, 15952],
    [13633, 13824, 14397, 14779, 14970, 15352, 15543, 15734, 15925, 16116, 16498, 19172, 19745, 19936],
    [13633, 14015, 14206, 14588, 14779, 14970, 15161, 15352, 15734, 15925, 16307, 16498, 18026, 18599],
    [15161, 15352, 15734, 15925, 16307, 16498, 16689, 16880, 18026, 18217, 18790, 20127, 20318, 20509],
    [16880, 17071, 17644, 18217, 18408, 18599, 18981, 19363, 20127, 20318, 20509, 20700, 20891, 21082],
    [12514, 12705, 13087, 13278, 13660, 13851, 14042, 14233, 14615, 14806, 14997, 15761, 15952, 18053, 18244],
    [12514, 12896, 13087, 13469, 13660, 13851, 14042, 14233, 14615, 14997, 15570, 15761, 15952, 16907, 17098],
    [14815, 15006, 15388, 15579, 15770, 15961, 16152, 16534, 16725, 17107, 17298, 17489, 17680, 17871, 18253],
    [15925, 16689, 17071, 17262, 17453, 18026, 18217, 18790, 18981, 19172, 19554, 19745, 19936, 20127, 20318, 20509],
    [15961, 16152, 16534, 16725, 17107, 17298, 17489, 17680, 18062, 18253, 18826, 19017, 19972, 20163, 20354, 20545],
    [14815, 15006, 15388, 15579, 15961, 16152, 16343, 16534, 16916, 17107, 17489, 17680, 17871, 18062, 18253, 19590, 19781],
    [14051, 14242, 14624, 15006, 15197, 15388, 15579, 15770, 16152, 16343, 16725, 16916, 17107, 17298, 17489, 18062, 18253, 18635, 18826, 19017],
    [14624, 14815, 15197, 15388, 15579, 15770, 15961, 16343, 16725, 16916, 17107, 17298, 17489, 17680, 17871, 18062, 18635, 18826, 19208, 19399],
    [14242, 14624, 14815, 15197, 15388, 15579, 15770, 15961, 16916, 17107, 17298, 17489, 17680, 18062, 18253, 18826, 19017, 19399, 19781, 19972, 20163, 20354, 20545],
    [14624, 15006, 15197, 15579, 15770, 15961, 16152, 16343, 16725, 16916, 17298, 17489, 17680, 17871, 18062, 18635, 18826, 19208, 19399, 19972, 20163, 20354, 20545],
]
PACK = [6, 15, 20, 24, 26, 28]   # indices into ATOMS, pairwise disjoint
Y = {1: "1/2", 5: "1/5", 6: "1/5", 7: "1/3", 8: "1/3", 10: "1/5", 11: "1/5", 14: "1/2", 15: "1/3", 16: "1/3", 19: "1", 22: "1", 25: "1/2", 28: "3/5", 29: "1/5", 31: "2/5", 35: "1/5", 36: "1/3"}   # fractional packing of ATOMS
T_BIP = [-24513, -24079, -23707, -23692, -23176, -23119, -22768, -22305, -22119, -21988, -21742, -21295, -21266, -20924, -20653, -20579, -20283, -19704, -19567, -19351, -19338, -19328, -18948, -18944, -18755, 12505, 12687, 12705, 13078, 13260, 13278, 13442, 13642, 13651, 13660, 13669, 13824, 14024, 14042, 14242, 14397, 14606, 14615, 14779, 14788, 14806, 14815, 14979, 15006, 15161, 15388, 15570, 15734, 15934, 15961, 16307, 16534, 16689, 16725, 16880, 17298, 17453, 17644, 17871, 18217, 18408, 18444, 18635, 18790, 18981, 19208, 19363, 19554, 19590, 19754, 19772, 19945, 19963, 20136, 20154, 20536, 20709, 20718, 20909, 20918, 21091, 21282, 21300, 21482, 21864, 22246, 22437, 22819, 23127, 24846, 28087]
T = [-24513, -24079, -23707, -23692, -23176, -23119, -22305, -22119, -21988, -21742, -21295, -21266, -20924, -20579, -19704, -19567, -19351, -19338, -19328, -18948, -18944, 12505, 12687, 12705, 13078, 13260, 13278, 13442, 13642, 13651, 13660, 13669, 13824, 14024, 14042, 14242, 14397, 14606, 14615, 14779, 14788, 14806, 14815, 15006, 15161, 15388, 15570, 15734, 15934, 15961, 16307, 16534, 16689, 16725, 16880, 17298, 17453, 17644, 17871, 18217, 18408, 18444, 18635, 18790, 18981, 19208, 19363, 19554, 19590, 19754, 19772, 19945, 19963, 20136, 20154, 20536, 20709, 20718, 20909, 20918, 21282, 21300, 21482, 21864, 22246, 22437, 22819, 23127, 24846, 28087]


def two_colourable(V, nb):
    col = {}
    for s in sorted(V):
        if s in col:
            continue
        col[s] = 0
        st = [s]
        while st:
            u = st.pop()
            for v in nb[u] & V:
                if v not in col:
                    col[v] = 1 - col[u]
                    st.append(v)
                elif col[v] == col[u]:
                    return False
    return True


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
    deg = Counter(len(nb[v]) for v in U)
    print(f"F (mobterm_lk16.replay_full, L = 10): |U∩X| = {len(U)}, |E(F)| = {len(Efin)}, "
          f"max degree {max(len(nb[v]) for v in U)}")
    print(f"   [{time.time() - t0:.0f} s] rebuilt F", file=sys.stderr, flush=True)

    # 2. packing
    assert len({frozenset(A) for A in ATOMS}) == len(ATOMS)
    sizes = Counter()
    for A in ATOMS:
        A = set(A)
        assert A <= U
        got = lk7.certify_exact(A, nb)
        assert got is not None
        (wv, al), x = got
        assert wv > al
        sizes[(len(A), str(wv), al)] += 1
    print(f"2. {len(ATOMS)} vertex sets A in U, each with F[A] certified not h-perfect (census.check_point, w = 1, "
          f"rational x, w.x > alpha); (size, w.x, alpha): {sorted(sizes.items())}")
    seen = set()
    for j in PACK:
        assert not (set(ATOMS[j]) & seen)
        seen |= set(ATOMS[j])
    m = len(PACK)
    y = {j: Fraction(q) for j, q in Y.items()}
    assert all(q > 0 for q in y.values())
    load = Counter()
    for j, q in y.items():
        for v in ATOMS[j]:
            load[v] += q
    assert max(load.values()) <= 1
    ystar = sum(y.values())
    tlo = -(-ystar.numerator // ystar.denominator)
    assert tlo >= m
    print(f"   PACK: {m} of them pairwise disjoint (checked): sizes {[len(ATOMS[j]) for j in PACK]}")
    print(f"   => nu_nhp(F) >= {m}   [exact computation + paper proof]")
    print(f"   Y: fractional packing of {len(y)} atoms, max vertex load {max(load.values())}, total {ystar} "
          f"= {float(ystar):.4f}")
    print(f"   => tau*_nhp(F) >= {ystar} and tau_nhp(F) >= {tlo}   [exact computation + paper proof]")
    print(f"   [{time.time() - t0:.0f} s] packing", file=sys.stderr, flush=True)

    # 3. transversals
    TB = set(T_BIP)
    assert len(TB) == len(T_BIP) and TB <= U and two_colourable(U - TB, nb)
    print(f"3. F - T_BIP is bipartite for |T_BIP| = {len(TB)} (checked)")
    TT = set(T)
    assert len(TT) == len(T) and TT <= U and TT <= TB
    kinds = Counter()
    for B in lk9.blocks(U - TT, nb):
        if len(B) <= 1:
            kinds["edge"] += 1
        elif lk9.bipartite(B):
            kinds["bipartite"] += 1
        else:
            dg = Counter(v for e in B for v in e)
            assert all(d == 2 for d in dg.values()) and len(dg) == len(B) and len(B) % 2 == 1
            kinds["odd cycle"] += 1
    print(f"   every block of F - T is an edge, bipartite or an odd cycle, for |T| = {len(TT)} (T subset of T_BIP); "
          f"blocks: {sorted(kinds.items())}")
    print(f"   => tau_nhp(F) <= {len(TT)}   [exact computation + paper proof]")
    print(f"   T = {sorted(TT)}")
    print(f"SUMMARY: nu_nhp(F) >= {m};  {ystar} <= tau*_nhp(F);  {tlo} <= tau_nhp(F) <= {len(TT)}   (L = 11 host, MOBTERM_LK11/LK12: 2 <= nu <= 22, "
          f"6 <= tau <= 22)")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - t0:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
