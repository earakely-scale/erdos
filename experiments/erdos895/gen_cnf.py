# Mirrors the Lean defs triClauses ++ schurClauses (same clause order), N = 18.
# Regenerate the certificate (CaDiCaL 2.1.2, as shipped with the Lean toolchain; byte-identical output):
#   python3 experiments/erdos895/gen_cnf.py 18 > ErdosSwarm/Erdos895/sat18.cnf
#   cadical --lrat --no-binary ErdosSwarm/Erdos895/sat18.cnf ErdosSwarm/Erdos895/sat18.lrat   # exit 20 = UNSAT
# `gen_cnf.py 17 | cadical` is SATISFIABLE; ErdosSwarm.Erdos895.edges17 is its model.
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 18
def var(i, j): return N * (i - 1) + (j - 1) + 1   # DIMACS var; Lean index = var - 1
cl = []
for i in range(1, N + 1):
    for j in range(i + 1, N + 1):
        for k in range(j + 1, N + 1):
            cl.append([-var(i, j), -var(i, k), -var(j, k)])
for a in range(1, N + 1):
    for b in range(a + 1, N - a + 1):
        cl.append([var(a, b), var(a, a + b), var(b, a + b)])
print(f"p cnf {N * N} {len(cl)}")
for c in cl: print(" ".join(map(str, c)) + " 0")
