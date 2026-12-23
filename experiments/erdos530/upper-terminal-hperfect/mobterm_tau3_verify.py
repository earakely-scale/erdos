"""Independent re-check of mobterm_tau3.log (P9p, t-778d15b1aa), sharing no search or hitting-set code with
mobterm_tau3.py.  It rebuilds H = M(7,7) and G[X] = ep2.embed_mobius(7,7,9,5,5,30,5), parses every logged witness
(H-vertices, indices of H-edges in sorted(paths)) and checks:
  1. the H-edges form a K4 subdivision: exactly four vertices of degree 3, the rest of degree 2, connected, and
     the logged H-vertex list is exactly its vertex set;
  2. each of the four faces (the cycle through three branch vertices) is odd in G (sum of routed path lengths);
  3. the union of the routed paths induces in G[X] exactly the subdivision (no extra G-edge);
  4. hitting: for every 5-set T of H-sites some witness avoids T.  Done by a different method from the logged
     run: for each witness, the H-sites it avoids; a 5-set T is a hitting set iff no witness lies in the complement
     of T, checked by iterating over the 49-choose-44 complements as bitmasks against witness masks with numpy.
Non-h-perfection of each witness is ep3.check_atom_full's certificate (re-run with --cert, ~30 s).
Run: python3 -B mobterm_tau3_verify.py mobterm_tau3.log [--cert]
"""
from itertools import combinations
import argparse
import re
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")

import numpy as np                                 # noqa: E402
import ep                                          # noqa: E402
import ep2                                         # noqa: E402
import ep3                                         # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("log")
    ap.add_argument("--cert", action="store_true")
    a = ap.parse_args()
    k = 7
    adjH, idx, closure, place, paths, sites, S, Dl, _ = ep2.embed_mobius(k, k, 9, 5, 5, 30, 5)
    ix = {p: i for i, p in enumerate(sites)}
    hadj = ep.host_adj(sites, S, Dl)
    E = sorted(paths)
    P = {e: [ix[p] for p in paths[e]] for e in E}
    assert len(E) == 91 and all(len(P[e]) % 2 == 0 for e in E)      # odd length paths
    site_of = {v: ix[place[v]] for v in place}
    wit = []
    for line in open(a.log):
        m = re.match(r"\s+W(\d+): H-vertices \[([^\]]*)\] edges \[([^\]]*)\]", line)
        if m:
            assert int(m.group(1)) == len(wit)
            wit.append(([int(x) for x in m.group(2).split(",")], [int(x) for x in m.group(3).split(",")]))
    assert wit
    for Vh, ei in wit:
        es = [E[i] for i in ei]
        deg = {}
        for u, v in es:
            assert v in adjH[u]
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        assert sorted(deg) == sorted(Vh)
        br = [v for v in deg if deg[v] == 3]
        assert len(br) == 4 and all(deg[v] in (2, 3) for v in deg)
        assert len(es) == len(deg) + 2                  # K4 subdivision: |E| = |V| + 2, connected below
        nb = {v: [] for v in deg}
        for e in es:
            nb[e[0]].append(e)
            nb[e[1]].append(e)
        # trace the six branch-to-branch paths, G-length of each
        glen = {}
        for b in br:
            for e0 in nb[b]:
                cur, e, L = b, e0, 0
                while True:
                    L += len(P[e]) - 1
                    cur = e[1] if e[0] == cur else e[0]
                    if deg[cur] == 3:
                        break
                    e = [f for f in nb[cur] if f != e][0]
                key = frozenset((b, cur))
                assert len(key) == 2
                glen.setdefault(key, set()).add(L)
        assert len(glen) == 6 and all(len(s) == 1 for s in glen.values())
        for tri in combinations(br, 3):
            assert sum(next(iter(glen[frozenset(p)])) for p in combinations(tri, 2)) % 2 == 1
        U = set()
        for e in es:
            U |= set(P[e])
        gedges = {frozenset(uv) for e in es for uv in zip(P[e], P[e][1:])}
        induced = {frozenset((u, v)) for u in U for v in U if u < v and hadj[u] >> v & 1}
        assert induced == gedges
        assert {v for v in place if site_of[v] in U} == set(Vh)
        if a.cert:
            _, _, cert = ep3.check_atom_full(sites, S, Dl, tuple(sorted(U)), hadj, holes_check=False)
            assert cert is not None and cert[3] == cert[4] + 1
    print(f"{len(wit)} witnesses: K4 subdivisions of H with four odd faces in G, inducing exactly their "
          f"subdivision in G[X]" + (", ep3 certificates re-run" if a.cert else ""))
    # hitting: witness masks over the 49 H-sites (uint64)
    wm = np.array([sum(1 << v for v in Vh) for Vh, _ in wit], dtype=np.uint64)
    full = (1 << 49) - 1
    cnt = 0
    for T in combinations(range(49), 5):
        comp = full
        for v in T:
            comp &= ~(1 << v)
        cnt += 1
        if cnt % 200000 == 0:
            print(f"  {cnt} 5-sets", file=sys.stderr)
        # some witness avoids T  <=>  some witness mask is a subset of comp
        avoid = np.uint64(full ^ comp)
        assert bool(np.any((wm & avoid) == 0)), f"5-set {T} hits every witness"
    print(f"all {cnt} 5-sets of H-sites miss some witness => tau_nhp >= 6 (interior vertices of a routed path are "
          f"dominated by its ends, mobterm_tau2.md section 2)")


if __name__ == "__main__":
    main()
