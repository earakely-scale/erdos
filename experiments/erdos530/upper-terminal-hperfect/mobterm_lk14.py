"""MOBTERM_LK14 (Erdős #530, BOUND P9ay, t-334ea99f06): certified lower bounds that close both transversal routes
to nu_nhp(H) for the L=11 host H = G[X] + S of MOBTERM_LK6/LK7/LK9/LK11 (X = ep2.embed_mobius(11,11,9,5,5,30,5),
S = mobterm_lk6_S_L11.txt).

  1. [paper proof] If y >= 0 weights odd cycles of H with sum_{C ∋ v} y_C <= 1 for every vertex v (a fractional
     odd cycle packing), then every odd cycle transversal T has |T| >= sum_C y_C:
         sum_C y_C <= sum_C y_C |C ∩ T| = sum_{v in T} sum_{C ∋ v} y_C <= |T|.
     The same holds for LK9's T' (every block of H - T' that contains an S edge is bipartite) and any packing of
     odd cycles that each use an S edge: such a cycle avoiding T' would lie in one block of H - T' that contains
     an S edge and is not bipartite.
  2. [exact computation] mobterm_lk14_cert.txt holds two packings with integer weights a_C over D = 10^6
     (lines "O a v1 .. vk": odd cycles of H; lines "T a v1 .. vk": odd cycles of H through an S edge).  This script
     rebuilds H with mobterm_lk7.build() and checks combinatorially that every listed cycle is a simple cycle of H
     (consecutive vertices adjacent, closing edge included), has odd length, T cycles use an S edge, every
     vertex load is <= D, and the totals exceed 19*D.  Hence min |T| >= 20 and min |T'| >= 20.
     The packings were found by column generation (LP via HiGHS, pricing by Dijkstra on the parity double
     cover); the search is not part of this check, only the listed certificates are.
Imports (ep2, ep3, census, mobterm_lk4, mobterm_tau6, mobterm_lk7) are unchanged.
Run: python3 -IB mobterm_lk14.py > mobterm_lk14.log (timing on stderr).
"""
import hashlib
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk7 as lk7   # noqa: E402

assert __debug__, "run without -O"

D = 10**6
CERT_SHA = "017eb45a3aa929fbc180d8fa5fe639f391cf5157c09f486ea63202f44af63220"
# the 22-vertex odd cycle transversal of MOBTERM_LK11 (upper bound for both minima)
T_H = [10977, 12687, 14406, 16134, 17662, 17853, 18426, 18617, 19190, 19372, 19390, 19563, 19581, 19763, 19954,
       20527, 20718, 21291, 23010, 24729, 26457, 28185]


def bipartite_minus(X, nb, T):
    col = {}
    for s in sorted(X - T):
        if s in col:
            continue
        col[s] = 0
        st = [s]
        while st:
            u = st.pop()
            for v in nb[u]:
                if v in T:
                    continue
                if v not in col:
                    col[v] = 1 - col[u]
                    st.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def check_packing(fam, nb, Sset, need_s):
    load = {}
    tot = 0
    lens = []
    for a, c in fam:
        k = len(c)
        assert a > 0 and k >= 3 and k % 2 == 1 and len(set(c)) == k
        edges = [frozenset((c[i], c[(i + 1) % k])) for i in range(k)]
        assert all(c[(i + 1) % k] in nb[c[i]] for i in range(k))
        if need_s:
            assert any(e in Sset for e in edges)
        for v in c:
            load[v] = load.get(v, 0) + a
        tot += a
        lens.append(k)
    assert max(load.values()) <= D
    return tot, max(load.values()), len(load), min(lens), max(lens)


def main():
    t0 = time.time()
    adjH, idx, closure, place, paths, X, E, S, nb = lk7.build()
    Sset = {frozenset(p) for p in S}
    print(f"H = G[X] + S: |X| = {len(X)}, |E(G[X])| = {len(E)}, |S| = {len(S)}")
    print(f"   [{time.time() - t0:.0f} s build]", file=sys.stderr)
    TH = set(T_H)
    assert len(TH) == 22 and TH <= X and bipartite_minus(X, nb, TH)
    print("0. H - T_H is bipartite for the 22-set T_H of MOBTERM_LK11 (checked), so min|T| <= 22 and min|T'| <= 22")

    raw = (HERE / "mobterm_lk14_cert.txt").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == CERT_SHA
    fam = {"O": [], "T": []}
    for ln in raw.decode().splitlines():
        f = ln.split()
        c = [int(x) for x in f[2:]]
        assert all(v in X for v in c)
        fam[f[0]].append((int(f[1]), c))
    assert set(fam) == {"O", "T"}
    res = {}
    for tag, need_s, name in (("O", False, "odd cycles of H"), ("T", True, "odd cycles of H through an S edge")):
        tot, mx, nv, lo, hi = check_packing(fam[tag], nb, Sset, need_s)
        val = Fraction(tot, D)
        lb = -(-tot // D)
        res[tag] = (val, lb)
        print(f"{1 if tag == 'O' else 2}. packing '{tag}': {len(fam[tag])} {name}, lengths {lo}..{hi}, "
              f"{nv} vertices covered, max load {mx}/{D} <= 1 (checked)")
        print(f"   total weight {tot}/{D} = {float(val):.6f}  =>  lower bound {lb}   [paper proof + exact computation]")
        assert lb >= 20
    print(f"   => every odd cycle transversal T of H has {res['O'][1]} <= |T| <= 22")
    print(f"   => every T' of MOBTERM_LK9 (S-blocks of H - T' bipartite) has {res['T'][1]} <= |T'| <= 22")
    print(f"SUMMARY: the OCT route gives nu_nhp(H) <= |T| with |T| >= {res['O'][1]}, and LK9's route gives "
          f"at best nu_nhp(H) <= 1 + {res['T'][1]} = {1 + res['T'][1]}; neither route reaches 16 or below")
    print("ALL CHECKS PASSED")
    print(f"time {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
