# CNF "J(n, k) has a proper q-colouring", mirroring the Lean defs in ErdosSwarm/Erdos835Four.lean
# (same vertex order, same clause order). Vertex i is the i-th k-subset of {0, …, n-1} in
# itertools.combinations (lexicographic) order; DIMACS variable q*i + c + 1 (Lean index q*i + c)
# says "vertex i has colour c". Clauses: one "some colour" clause per vertex, then for each
# adjacent pair i < j (intersection of size k - 1) and colour c, "not both colour c".
# Regenerate the certificate (CaDiCaL 2.1.2, as shipped with the Lean toolchain; byte-identical output):
#   python3 experiments/erdos835/even/gen_cnf.py 8 4 5 > ErdosSwarm/Erdos835/j84.cnf
#   cadical --lrat --no-binary ErdosSwarm/Erdos835/j84.cnf ErdosSwarm/Erdos835/j84.lrat   # exit 20 = UNSAT
# `gen_cnf.py 8 4 6 | cadical` is SATISFIABLE (J(8, 4) is 6-colourable); ErdosSwarm.Erdos835.Four.col6 is its model.
import sys, itertools
n, k, q = (int(a) for a in sys.argv[1:4])
V = list(itertools.combinations(range(n), k))
cl = [[q * i + c + 1 for c in range(q)] for i in range(len(V))]
for i in range(len(V)):
    for j in range(i + 1, len(V)):
        if len(set(V[i]) & set(V[j])) == k - 1:
            for c in range(q):
                cl.append([-(q * i + c + 1), -(q * j + c + 1)])
print(f"p cnf {q * len(V)} {len(cl)}")
for c in cl: print(" ".join(map(str, c)) + " 0")
