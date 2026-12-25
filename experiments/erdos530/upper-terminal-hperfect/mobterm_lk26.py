"""MOBTERM_LK26 (Erdős #530, BOUND P9bl, t-1b7295077e): certified odd cycle transversal lower bounds for the two
138-edge covers H' = G[X] + S' of MOBTERM_LK10/LK17/LK21 (X = ep2.embed_mobius(11,11,9,5,5,30,5), S' =
mobterm_lk10_S138.txt or mobterm_lk10_S138P.txt, SHA-256 checked by mobterm_lk17.host).

  1. [paper proof] MOBTERM_LK14 §1: a fractional odd cycle packing y (vertex loads <= 1) bounds every odd cycle
     transversal, |T| >= sum y_C; if every cycle uses an S' edge it also bounds every LK9 set T'.
  2. [exact computation] mobterm_lk26_cert_<cover>.txt lists, per cover, packings "O a v1 .. vk" (odd cycles of H')
     and "T a v1 .. vk" (odd cycles of H' through an S' edge), weight a/10^6.  Each cycle is checked simple, odd,
     in H' (closing edge included), T cycles use an S' edge, every vertex load <= 10^6 in exact integers
     (mobterm_lk14.check_packing).  No solver is called.
  3. [exact computation] the 21-sets of MOBTERM_LK21 leave H' - T bipartite (upper bound 21 for both minima).
The packings were found by column generation (HiGHS LP, Dijkstra pricing on the parity double cover); the
search is not part of this check.  Imports (ep2, ep3, census, mobterm_lk4, mobterm_tau6, mobterm_lk7, mobterm_lk9,
mobterm_lk11, mobterm_lk12, mobterm_lk14, mobterm_lk17, mobterm_lk21) are unchanged.
Run: python3 -IB mobterm_lk26.py > mobterm_lk26.log (timing on stderr).
"""
import hashlib
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk14 as lk14  # noqa: E402
import mobterm_lk17 as lk17  # noqa: E402
import mobterm_lk21 as lk21  # noqa: E402

assert __debug__, "run without -O"
D = lk14.D
CERT = {
    "S138": ("mobterm_lk26_cert_S138.txt", "67681ce21e797921d5ba05279aa8cbc991c7450097d6a245633f7f5cfd974d6e", 18, 17),
    "S138P": ("mobterm_lk26_cert_S138P.txt", "8341fb7ad844800544fba80d6fb38cf7dda3879195e07eabf1cae8fcd7fa9e47", 18, 17),
}


def main():
    t0 = time.time()
    paths, X, E = lk17.base()
    print(f"G[X]: |X| = {len(X)}, |E(G[X])| = {len(E)}")
    summ = []
    for name, fn, sha in lk17.COVERS:
        S, nb = lk17.host(fn, sha, X, E)
        Sset = {frozenset(p) for p in S}
        print(f"== {name}: H' = G[X] + S' ({fn}, SHA-256 ok), |S'| = {len(S)}, |E(H')| = {len(E) + len(S)}")
        T = set(lk21.OCT[name])
        assert len(T) == 21 and T <= X and lk14.bipartite_minus(X, nb, T)
        print(f"   0. H' - T is bipartite for MOBTERM_LK21's 21-set (checked): min|T| <= 21 and min|T'| <= 21")
        cfn, csha, need_o, need_t = CERT[name]
        raw = (HERE / cfn).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == csha
        fam = {"O": [], "T": []}
        for ln in raw.decode().splitlines():
            f = ln.split()
            c = [int(x) for x in f[2:]]
            assert all(v in X for v in c)
            fam[f[0]].append((int(f[1]), c))
        assert set(fam) == {"O", "T"}
        lbs = {}
        for tag, need_s, desc, need in (("O", False, "odd cycles of H'", need_o),
                                        ("T", True, "odd cycles of H' through an S' edge", need_t)):
            tot, mx, nv, lo, hi = lk14.check_packing(fam[tag], nb, Sset, need_s)
            lb = -(-tot // D)
            lbs[tag] = lb
            print(f"   {1 if tag == 'O' else 2}. packing '{tag}' ({cfn}): {len(fam[tag])} {desc}, lengths {lo}..{hi}, "
                  f"{nv} vertices covered, max load {mx}/{D} <= 1 (checked)")
            print(f"      total weight {tot}/{D} = {float(Fraction(tot, D)):.6f}  =>  lower bound {lb}")
            assert lb == need
        print(f"   => {name}: {lbs['O']} <= min OCT |T| <= 21;  {lbs['T']} <= min LK9 |T'| <= 21")
        summ.append(f"{name}: OCT in [{lbs['O']},21], T' in [{lbs['T']},21]")
        print(f"   [{name} {time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
    print("SUMMARY: " + "; ".join(summ) + "; the solver-reported 14/16 of LK21 are superseded; exact OCT open")
    print("ALL CHECKS PASSED")
    print(f"time {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
