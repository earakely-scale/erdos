#!/usr/bin/env python3
"""Independent stdlib check of the Erdős #762 witness in ErdosSwarm/Erdos762.lean.

Run from the repository root: python3 experiments/erdos762/check.py

* the edge list in Erdos762.lean equals gen_cnf.py's, and gen_cnf.py reproduces both CNFs;
* omega(G) = 4 (all 5-subsets checked, and the K4 {0, 1, 2, 3});
* chi(G) = 7: col7 is proper, and a backtracking search finds no proper 6-colouring;
* zeta(G) = 4: cls is a cocolouring, and a backtracking search finds no 3-cocolouring.
The two searches are independent of CaDiCaL and of the LRAT replay.
"""
import ast
import os
import re
import sys
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_cnf  # noqa: E402

N = 19
ok = True


def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and cond


src = open("ErdosSwarm/Erdos762.lean").read()
m = re.search(r"def edges : List \(ℕ × ℕ\) :=\s*(\[.*?\])\n\n", src, re.S)
lean_edges = ast.literal_eval(m.group(1))
E = gen_cnf.edges()
check("Lean edges == gen_cnf edges (%d)" % len(E), lean_edges == E)
adj = [[False] * N for _ in range(N)]
for u, v in E:
    adj[u][v] = adj[v][u] = True

for kind, path in [("col", "ErdosSwarm/Erdos762/col6.cnf"), ("cocol", "ErdosSwarm/Erdos762/cocol3.cnf")]:
    nv, cls = getattr(gen_cnf, kind)()
    text = "p cnf %d %d\n" % (nv, len(cls)) + "".join(" ".join(map(str, c)) + " 0\n" for c in cls)
    check("gen_cnf.py %s reproduces %s" % (kind, path), open(path).read() == text)

# omega = 4
check("{0,1,2,3} is a clique", all(adj[a][b] for a, b in combinations(range(4), 2)))
check("no K5 (all 11628 5-subsets)",
      not any(all(adj[a][b] for a, b in combinations(s, 2)) for s in combinations(range(N), 5)))

# chi = 7
col7 = ast.literal_eval(re.search(r"def col7 : List \(Fin 7\) := (\[.*?\])", src).group(1))
check("col7 is a proper 7-colouring", len(col7) == N and all(col7[u] != col7[v] for u, v in E))


def colourable(k):
    c = [-1] * N

    def go(v, used):
        if v == N:
            return True
        for x in range(min(used + 1, k)):  # symmetry: colours in order of first use
            if all(c[u] != x for u in range(v) if adj[u][v]):
                c[v] = x
                if go(v + 1, max(used, x + 1)):
                    return True
        c[v] = -1
        return False

    return go(0, 0)


check("no proper 6-colouring (backtracking)", not colourable(6))


# zeta = 4
def cls_of(a):
    return 1 if a < 4 else 2 if a < 8 else 3 if a < 12 else 0


def is_cocolouring(f, k):
    for p in range(k):
        S = [v for v in range(N) if f[v] == p]
        pairs = list(combinations(S, 2))
        if not (all(adj[a][b] for a, b in pairs) or not any(adj[a][b] for a, b in pairs)):
            return False
    return True


check("cls is a 4-cocolouring", is_cocolouring([cls_of(a) for a in range(N)], 4))


def cocolourable(k):
    f = [-1] * N
    kind = [None] * k  # None: undecided, 'K': clique, 'I': independent

    def go(v, used):
        if v == N:
            return True
        for p in range(min(used + 1, k)):
            S = [u for u in range(v) if f[u] == p]
            a = [adj[u][v] for u in S]
            old = kind[p]
            if S and old is None:
                new = 'K' if all(a) else 'I' if not any(a) else 'X'
            elif old == 'K':
                new = 'K' if all(a) else 'X'
            elif old == 'I':
                new = 'I' if not any(a) else 'X'
            else:
                new = None
            if new == 'X':
                continue
            f[v], kind[p] = p, new
            if go(v + 1, max(used, p + 1)):
                return True
            f[v], kind[p] = -1, old
        return False

    return go(0, 0)


check("no 3-cocolouring (backtracking)", not cocolourable(3))
check("sanity: the search finds a 4-cocolouring", cocolourable(4))
print("ALL PASS" if ok else "SOME CHECK FAILED")
sys.exit(0 if ok else 1)
