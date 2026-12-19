"""Self-test of hdd.dd: on seeded random graphs (n <= 7) the DD vertex set equals the brute-force vertex set
(every n-subset of rows, incl. x >= 0, solved exactly; feasible nonsingular solutions)."""
import sys, random, itertools
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import hdd

def solve(M, b):
    n = len(M); A = [list(map(Fraction, r)) + [Fraction(bi)] for r, bi in zip(M, b)]
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] != 0), None)
        if p is None: return None
        A[c], A[p] = A[p], A[c]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c] / A[c][c]; A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return tuple(A[i][n] / A[i][i] for i in range(n))

rng = random.Random(530)
nfrac = ntest = 0
for t in range(int(sys.argv[1]) if len(sys.argv) > 1 else 120):
    n = rng.choice((5, 6, 6, 7, 7))
    p = rng.choice((0.35, 0.5, 0.65))
    sites = list(range(n)); edges = [(a, b) for a in sites for b in sites if a < b and rng.random() < p]
    deg = {v: 0 for v in sites}
    for a, b in edges: deg[a] += 1; deg[b] += 1
    if min(deg.values()) == 0: continue
    A, adj, R, nh = hdd.rows_of(sites, edges)
    rays = hdd.dd(n, R, log=lambda s: None)
    V1 = {tuple(Fraction(x, r[n]) for x in r[:n]) for r in rays}
    cons = [([1 if j == i else 0 for j in range(n)], 0, -1) for i in range(n)]  # -x_i <= 0
    full = [([c if j in S else 0 for j in range(n)], rhs, 1) for S, c, rhs in R]
    allr = [(row, rhs, 1) for row, rhs, _ in full]
    V2 = set()
    rowsN = [([1 if j == i else 0 for j in range(n)], 0) for i in range(n)] + [(row, rhs) for row, rhs, _ in full]
    for sub in itertools.combinations(range(len(rowsN)), n):
        x = solve([rowsN[i][0] for i in sub], [rowsN[i][1] for i in sub])
        if x is None or any(v < 0 for v in x): continue
        if all(sum(a * v for a, v in zip(row, x)) <= rhs for row, rhs in rowsN[n:]): V2.add(x)
    assert V1 == V2, (sites, edges, len(V1), len(V2))
    ntest += 1; nfrac += any(any(v.denominator != 1 for v in x) for x in V1)
print(f"hdd selftest: {ntest} random graphs, DD vertex set == brute-force vertex set; {nfrac} have a fractional vertex")
