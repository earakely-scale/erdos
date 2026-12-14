#!/usr/bin/env python3
"""Write the two CNFs of ErdosSwarm/Erdos762.lean (Erdős #762, Steiner's counterexample shape).

G has vertices 0..18. 0-3, 4-7, 8-11 are three K4's; H = G[0..11] has every cross pair as an edge
except HBAR (a triangle-free tripartite graph with independence number 4). Vertex 12 + i is adjacent
exactly to FAM[i] (a K4-free subset of H); 12..18 are pairwise non-adjacent.

  gen_cnf.py col   -> "G has a proper 6-colouring" (var 6*v + c + 1: v has colour c)
  gen_cnf.py cocol -> "G has a 3-cocolouring" (var 3*v + p + 1: v in class p; var 57 + p + 1:
                      class p is a clique; it is independent otherwise)

From the repository root (both byte-identical to the committed files; cadical exits 20 = UNSAT):
  python3 experiments/erdos762/gen_cnf.py col   > ErdosSwarm/Erdos762/col6.cnf
  python3 experiments/erdos762/gen_cnf.py cocol > ErdosSwarm/Erdos762/cocol3.cnf
  cadical --lrat --no-binary ErdosSwarm/Erdos762/col6.cnf ErdosSwarm/Erdos762/col6.lrat
  cadical --lrat --no-binary ErdosSwarm/Erdos762/cocol3.cnf ErdosSwarm/Erdos762/cocol3.lrat
"""
import sys
from itertools import combinations
HBAR = [(0, 5), (0, 8), (0, 9), (0, 10), (1, 5), (1, 6), (1, 8), (2, 4), (2, 5), (2, 7), (2, 10),
        (3, 7), (3, 10), (3, 11), (4, 8), (4, 9), (4, 11), (5, 11), (6, 9), (6, 10), (6, 11),
        (7, 8), (7, 9)]
FAM = [(1, 2, 3, 4, 5, 8, 10, 11), (1, 3, 4, 6, 7, 8, 9, 11), (1, 2, 3, 4, 6, 10, 11),
       (1, 3, 4, 5, 7, 9, 11), (1, 3, 4, 6, 8, 9, 10), (2, 4, 6, 7, 8, 10, 11), (1, 3, 4, 5, 9, 10)]
N = 19
def edges():
    E = [(u, v) for u, v in combinations(range(12), 2) if (u, v) not in HBAR]
    E += [(v, 12 + i) for i, S in enumerate(FAM) for v in S]
    return sorted(E)
def col():
    E = edges()
    cls = [[6 * v + c + 1 for c in range(6)] for v in range(N)]
    cls += [[-(6 * u + c + 1), -(6 * v + c + 1)] for u, v in E for c in range(6)]
    return 6 * N, cls
def cocol():
    E = set(edges())
    cls = [[3 * v + p + 1 for p in range(3)] for v in range(N)]
    for u, v in combinations(range(N), 2):
        for p in range(3):
            t = 3 * N + p + 1
            cls.append([-(3 * u + p + 1), -(3 * v + p + 1), t if (u, v) in E else -t])
    return 3 * N + 3, cls
if __name__ == "__main__":
    nv, cls = {"col": col, "cocol": cocol}[sys.argv[1]]()
    print(f"p cnf {nv} {len(cls)}")
    for c in cls:
        print(" ".join(map(str, c)) + " 0")
