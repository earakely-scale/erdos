"""P9i (MOBTERM section 4 [open], task t-66e68d8b38): exact tau_nhp of the full k=3 Moebius host G[X] of
ep2.embed_mobius(3, 3, 9, 5, 5, 30, 5).  Result: tau_nhp(G[X]) = 2.  See MOBTERM_TAU.md.

Upper bound (the [paper proof] is MOBTERM_TAU.md section 2; this script asserts its hypotheses on the instance):
  for each pair {a, b} of the three closure paths, S = {an interior vertex of a, an interior vertex of b}, and
  for every interior vertex v of the third closure path c, the graph G[X] - S - v is bipartite (checked by an
  explicit 2-colouring of every edge).  Also: G[X] is triangle-free, every routed path has odd length, the
  interiors of the routed paths have degree 2 in G[X], and every edge of G[X] lies on a routed path.
Lower bound: the nine witnesses of mobterm_k3masks.py (MOBTERM section 4, cx-brisk-tern, thread entry 62646) are
  re-certified here with ep3.check_atom_full (w.x = alpha_w + 1); no single vertex lies in all nine (their
  intersection is empty) and the exact minimum hitting set of the nine (MILP, ep.solve_pack_cover, re-verified
  with integers) has size 2.  Consistency: every S above hits all nine witnesses.

Deterministic; timings on stderr only; refuses to run without assertions.  Run: python3 -B mobterm_tau.py
"""
from collections import deque
from itertools import combinations
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

import ep                                          # noqa: E402
import ep2                                         # noqa: E402
import ep3                                         # noqa: E402

MASKS = [0x73f8, 0x6de6, 0x6f17, 0x3c7d, 0x726f, 0x4adf, 0x49bf, 0x16df, 0x2d7b]   # mobterm_k3masks.py


def bipartite(vs, hadj):
    """Exact 2-colouring of G[vs]; asserts every edge is bichromatic, returns True or False."""
    V = set(vs)
    col = {}
    for s in sorted(V):
        if s in col:
            continue
        col[s] = 0
        dq = deque([s])
        while dq:
            u = dq.popleft()
            for w in V:
                if hadj[u] >> w & 1:
                    if w not in col:
                        col[w] = 1 - col[u]
                        dq.append(w)
                    elif col[w] == col[u]:
                        return False
    assert all(col[u] != col[w] for u, w in combinations(sorted(V), 2) if hadj[u] >> w & 1)
    return True


def main():
    t0 = time.time()
    adjH, idx, closure, place, paths, sites, S, Dl, tries = ep2.embed_mobius(3, 3, 9, 5, 5, 30, 5)
    ix = {p: i for i, p in enumerate(sites)}
    hadj = ep.host_adj(sites, S, Dl)
    n = len(sites)
    E = sorted(paths)
    assert n == 161 and len(E) == 15 and len(place) == 9 and len(closure) == 3
    print(f"G[X] = embed_mobius(3,3,9,5,5,30,5): {n} vertices, "
          f"{sum(bin(a).count('1') for a in hadj) // 2} edges, 15 routed paths (3 closure)")

    # structure: odd paths, interiors of degree 2, edges = path edges, triangle-free
    P = {e: [ix[p] for p in paths[e]] for e in E}
    assert all((len(p) - 1) % 2 == 1 for p in P.values())
    pe = {frozenset(uv) for p in P.values() for uv in zip(p, p[1:])}
    edges = {frozenset((u, v)) for u in range(n) for v in range(u + 1, n) if hadj[u] >> v & 1}
    assert edges == pe
    for p in P.values():
        assert all(bin(hadj[v]).count("1") == 2 for v in p[1:-1])
    assert not any(hadj[u] >> v & 1 and hadj[u] & hadj[v] for u in range(n) for v in range(u + 1, n))
    print(f"every routed path has odd length {sorted({len(p) - 1 for p in P.values()})}; "
          "path interiors have degree 2; E(G[X]) = union of path edges; G[X] triangle-free")
    print(f"G[X] itself bipartite: {bipartite(range(n), hadj)}")

    # lower bound: the nine witnesses of mobterm_k3masks.py
    W = []
    for j, m in enumerate(MASKS):
        U = set()
        for b, e in enumerate(E):
            if m >> b & 1:
                U |= set(paths[e])
        vs = tuple(sorted(ix[p] for p in U))
        typ, lens, cert = ep3.check_atom_full(sites, S, Dl, vs, hadj, holes_check=True)
        assert cert is not None and cert[3] == cert[4] + 1
        W.append(frozenset(vs))
        print(f"witness {j}: mask {m:04x}, {len(vs)} vertices, {typ}, w.x = {cert[3]} = alpha_w + 1")
    assert not frozenset.intersection(*W)
    nu, tau, tauf, pack, hit = ep.solve_pack_cover(n, [sorted(w) for w in W])
    assert tau == 2 and len(hit) == 2 and all(set(hit) & w for w in W)
    assert not any(all(v in w for w in W) for v in range(n))
    print(f"lower bound: no vertex lies in all nine witnesses; exact min hitting set of the nine = {tau}")

    # upper bound: two closure-path interiors deleted, third closure path interior v -> bipartite
    C = sorted(closure)
    cnt = 0
    for a, b in combinations(C, 2):
        (c,) = [e for e in C if e not in (a, b)]
        for sa in P[a][1:-1]:
            for sb in P[b][1:-1]:
                Sdel = {sa, sb}
                assert all(Sdel & w for w in W)
                rest = [v for v in range(n) if v not in Sdel]
                assert not bipartite(rest, hadj)          # G[X] - S still has odd cycles (all through c)
                for v in P[c][1:-1]:
                    assert bipartite([u for u in rest if u != v], hadj)
                cnt += 1
    print(f"upper bound hypotheses: for all {cnt} sets S = {{interior of closure path a, interior of closure path b}}"
          " (all three pairs {a,b}), S hits all nine witnesses, G[X]-S is not bipartite, and G[X]-S-v is"
          " bipartite for every interior vertex v of the third closure path")
    ex = (P[C[0]][1], P[C[1]][1])
    print(f"example S = {{{sites[ex[0]]}, {sites[ex[1]]}}} (sites; first interior vertices of closure paths "
          f"{C[0]}, {C[1]})")
    print("tau_nhp(G[X]) = 2 at k=3 (upper bound: MOBTERM_TAU.md section 2 [paper proof] on these hypotheses)")
    print(f"done {time.time() - t0:.1f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
