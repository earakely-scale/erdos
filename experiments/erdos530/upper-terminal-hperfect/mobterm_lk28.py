"""MOBTERM_LK28 (Erdős #530, BOUND P9bn, t-1270fdb1df): a certified lower bound on every transversal that the
MOBTERM_LK9 / MOBTERM_LK11 upper-bound routes can use for the two 138-edge L=11 covers H' = G[X] + S'
(S' = mobterm_lk10_S138.txt or mobterm_lk10_S138P.txt, SHA-256 checked by mobterm_lk17.host).

  1. [paper proof] Let C be an odd cycle of H' that uses an S' edge.  (a) Every OCT T of H' meets C.  (b) Every T'
     as in MOBTERM_LK9 section 1 (every block of H' - T' containing an S' edge is bipartite) meets C: a cycle is
     2-connected, so if C avoids T' it lies in one block of H' - T', and that block contains an S' edge and is not
     bipartite.  Hence for any family of such cycles with weights y >= 0 and vertex loads <= 1, both min |T| and
     min |T'| are >= sum(y) (weak LP duality, hitting set vs fractional packing).
  2. [exact computation] the fractional packings in mobterm_lk28_packings.json (SHA-256 checked; found offline by
     column generation, search code not part of this check) are rechecked here with Fractions: each column is a
     simple cycle of H' with odd vertex count, its closing edge P[-1]P[0] is an S' edge, the weights are
     nonnegative rationals, and the packing value is sum(y) / max vertex load.
  3. [exact computation] the LK21 OCTs (21 vertices each) are rechecked to meet every column, as 1(a) requires.
No solver is used.  Imported modules are unchanged.  Run: python3 -IB mobterm_lk28.py > mobterm_lk28.log
(timing on stderr).
"""
import hashlib
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk17 as lk17  # noqa: E402
import mobterm_lk21 as lk21  # noqa: E402

assert __debug__, "run without -O"
DATA = "mobterm_lk28_packings.json"
DATA_SHA = "ec347894a0cc5dbf819a2735331003ddd4a53c79429bea7471c4625062863d3f"


def check_packing(cols, den, nb, Sset):
    load = {}
    total = Fraction(0)
    for P, num in cols:
        assert isinstance(num, int) and num > 0
        assert len(P) == len(set(P)) and len(P) % 2 == 1 and len(P) >= 3
        assert all(P[i + 1] in nb[P[i]] for i in range(len(P) - 1)) and P[0] in nb[P[-1]]
        assert frozenset((P[-1], P[0])) in Sset
        y = Fraction(num, den)
        total += y
        for v in P:
            load[v] = load.get(v, 0) + y
    m = max(load.values())
    return total / m, m, total


def main():
    t0 = time.time()
    raw = (HERE / DATA).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DATA_SHA
    data = json.loads(raw)
    den = data["den"]
    paths, X, E = lk17.base()
    results = {}
    for name, fn, sha in lk17.COVERS:
        S, nb = lk17.host(fn, sha, X, E)
        Sset = {frozenset(p) for p in S}
        cols = data["packings"][name]
        val, m, tot = check_packing(cols, den, nb, Sset)
        lb = math.ceil(val)
        lens = sorted(len(P) for P, _ in cols)
        nS = sum(1 for P, _ in cols if len(P) == 3)
        print(f"{name}: |S'| = {len(S)}; fractional packing of odd cycles through an S' edge: {len(cols)} columns, "
              f"lengths {lens[0]}..{lens[-1]} ({nS} triangles), weights in (1/{den})Z")
        print(f"   sum y = {tot} = {float(tot):.4f}, max vertex load = {m}, packing value = {float(val):.4f}")
        print(f"   => min |T'| (LK9 section 1) >= {lb} and min OCT >= {lb}   [paper proof + exact computation]")
        T = set(lk21.OCT[name])
        assert all(T & set(P) for P, _ in cols)
        print(f"   LK21 OCT ({len(T)} vertices) meets all {len(cols)} columns: True")
        print(f"   => LK9's lemma (nu <= 1 + |T'|) can give at best nu_nhp(H') <= {lb + 1}; "
              f"LK11's (nu <= |T|) at best nu_nhp(H') <= {lb}")
        results[name] = lb
    print("SUMMARY: " + "; ".join(f"{n}: min |T'| >= {b}, min OCT >= {b}" for n, b in results.items()))
    print("ALL CHECKS PASSED")
    print(f"time {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
