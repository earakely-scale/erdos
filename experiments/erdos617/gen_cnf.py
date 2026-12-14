# CNF for Erdos #617, r = 3: a 3-colouring of the edges of K_10 (vertices 0..9) in which every
# 4-set sees all 3 colours, with colours along the star of vertex 0 nondecreasing.
# Variable 3 * (10 * i + j) + c (DIMACS: + 1) means "edge {i, j}, i < j, has colour c".
# Clauses, in order: at least one colour per edge; at most one colour per edge; every 4-set a < b < c < d has an edge of
# each colour k; colour(0, j) <= colour(0, j + 1) for 1 <= j <= 8.
# Usage (from the repository root):
#   python3 experiments/erdos617/gen_cnf.py > ErdosSwarm/Erdos617/r3.cnf
#   cadical --seed=2 --lrat --no-binary ErdosSwarm/Erdos617/r3.cnf ErdosSwarm/Erdos617/r3.lrat   # exit 20 = UNSAT
# `gen_cnf.py 9 | cadical` (K_9, no star clauses) is SATISFIABLE; ErdosSwarm.Erdos617.Three.col9 is its model.
import itertools, sys
n = int(sys.argv[1]) if len(sys.argv) > 1 else 10
star = n == 10
var = lambda i, j, c: 3 * (10 * i + j) + c + 1
cl = []
for i in range(n):
    for j in range(i + 1, n):
        cl.append([var(i, j, c) for c in range(3)])
for i in range(n):
    for j in range(i + 1, n):
        for a in range(3):
            for b in range(a + 1, 3):
                cl.append([-var(i, j, a), -var(i, j, b)])
for S in itertools.combinations(range(n), 4):
    for k in range(3):
        cl.append([var(i, j, k) for i, j in itertools.combinations(S, 2)])
if star:
    for j in range(1, 9):
        for a in range(3):
            for b in range(a):
                cl.append([-var(0, j, a), -var(0, j + 1, b)])
print(f"p cnf {var(9, 9, 2)} {len(cl)}")
for c in cl:
    print(" ".join(map(str, c)) + " 0")
