#!/usr/bin/env python3
"""Check the Bondy-Erdos colouring of K_{4n-4} (odd n) has no monochromatic C_n.

V = A1 u A2 u A3 u A4, |Ai| = n-1.  Colour 0: edges inside each Ai (components of
n-1 vertices); colour 1: edges between A1 u A2 and A3 u A4 (bipartite); colour 2: edges
between A1 and A2 and between A3 and A4 (bipartite).  Odd n: no colour has an n-cycle,
so R3(C_n) >= 4n-3.  The check below is exhaustive (DFS over each colour class),
plus the colour-degree profile used by cegar.py's cubes.
Usage: python3 construction.py 5 7 9
"""
import itertools, random, sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from cegar import find_cycles


def colouring(n):
    m = 4 * (n - 1)
    part = [v // (n - 1) for v in range(m)]
    col = {}
    for u, v in itertools.combinations(range(m), 2):
        a, b = part[u], part[v]
        if a == b:
            col[(u, v)] = 0
        elif {a, b} in ({0, 1}, {2, 3}):
            col[(u, v)] = 2
        else:
            col[(u, v)] = 1
    return m, col


def no_cn_reason(adj, m, n):
    """Why the graph has no C_n: every component is smaller than n, or is bipartite
    (n odd); otherwise fall back to an exhaustive DFS ('dfs' / 'HAS C_n')."""
    seen, reasons = set(), set()
    for s in range(m):
        if s in seen:
            continue
        side, stack, comp, bip = {s: 0}, [s], [], True
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in range(m):
                if (adj[u] >> v) & 1:
                    if v not in side:
                        side[v] = 1 - side[u]
                        stack.append(v)
                    elif side[v] == side[u]:
                        bip = False
        seen |= set(comp)
        if len(comp) < n:
            reasons.add("small")
        elif bip and n % 2 == 1:
            reasons.add("bipartite")
        else:
            sub = [a if u in comp else 0 for u, a in enumerate(adj)]
            if find_cycles(sub, m, n, 1, random.Random(0)):
                return "HAS C_n"
            reasons.add("dfs")
    return "+".join(sorted(reasons))


def main():
    for n in map(int, sys.argv[1:] or ["5", "7", "9"]):
        m, col = colouring(n)
        adj = [[0] * m for _ in range(3)]
        for (u, v), c in col.items():
            adj[c][u] |= 1 << v
            adj[c][v] |= 1 << u
        found = [no_cn_reason(adj[c], m, n) for c in range(3)]
        prof = sorted((bin(adj[c][0]).count("1") for c in range(3)), reverse=True)
        print(f"n={n} m={m}: no C_{n} in colours 0,1,2 because {found}; "
              f"vertex colour degrees {prof}; {'OK' if 'HAS C_n' not in found else 'FAIL'}")


if __name__ == "__main__":
    main()
