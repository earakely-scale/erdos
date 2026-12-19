"""Search for a fractional vertex of HSTAB(G) (clique + odd-hole rows) with HiGHS on seeded random objectives.
HiGHS is a search tool only: every hit is rebuilt exactly (Fractions, from the tight rows) and certified by
census.check_point. Usage: python3 -B lpsearch.py open_graphs.json IDX TRIALS [reduce]"""
import sys, json, random
from fractions import Fraction as Fr
from pathlib import Path
T = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(T / "reach2_close"), str(T)]
import hdd, census
import reach2_atoms_ckpt as RC
census.alpha_w = RC.alpha_w_fast
import numpy as np
from scipy.optimize import linprog

# reduce_log: copied verbatim from reach2_close/lift.py (which runs on import)
def reduce_log(sites, edges):
    adj = {v: set() for v in sites}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    steps = []
    changed = True
    while changed:
        changed = False
        for v in sorted(adj):
            if len(adj[v]) != 2: continue
            ends = []
            for nb in sorted(adj[v]):
                prev, cur, part = v, nb, []
                while len(adj[cur]) == 2 and cur != v:
                    part.append(cur); nxt = next(iter(adj[cur] - {prev})); prev, cur = cur, nxt
                if cur == v: break
                ends.append(part)
            if len(ends) < 2: continue
            inner = list(reversed(ends[0])) + [v] + ends[1]
            if len(inner) >= 4:
                a, b, c, d = inner[:4]
                for z in (b, c):
                    for y in adj[z]: adj[y].discard(z)
                    del adj[z]
                adj[a].add(d); adj[d].add(a); steps.append((a, b, c, d)); changed = True
                break
    S = sorted(adj); E = sorted({(min(a, b), max(a, b)) for a in adj for b in adj[a]})
    return S, E, steps

def exact_vertex(n, R, x):
    tight = [r for r in R if abs(r[1] * sum(x[j] for j in r[0]) - r[2]) < 1e-7]
    rows = [([Fr(r[1]) if j in r[0] else Fr(0) for j in range(n)], Fr(r[2])) for r in tight]
    rows += [([Fr(1) if j == i else Fr(0) for j in range(n)], Fr(0)) for i in range(n) if abs(x[i]) < 1e-7]
    # Gaussian elimination: pick n independent rows, solve
    M = [r[0][:] + [r[1]] for r in rows]
    piv, rank = [], 0
    for c in range(n):
        p = next((i for i in range(rank, len(M)) if M[i][c] != 0), None)
        if p is None: return None
        M[rank], M[p] = M[p], M[rank]
        inv = 1 / M[rank][c]
        M[rank] = [v * inv for v in M[rank]]
        for i in range(len(M)):
            if i != rank and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[rank])]
        rank += 1
    if any(M[i][n] != 0 for i in range(rank, len(M))): return None
    return [M[i][n] for i in range(n)], tight

def main():
    gs = json.load(open(sys.argv[1])); idx = int(sys.argv[2]); trials = int(sys.argv[3])
    g = gs[idx]; sites, edges = g['sites'], [tuple(e) for e in g['edges']]
    if len(sys.argv) > 4:
        sites, edges, steps = reduce_log(sites, edges)[:3]
    A, adj, R, nh = hdd.rows_of(sites, edges)
    n = len(A)
    print(f"graph idx={idx} n={n} m={len(edges)} rows={len(R)} holes={nh}")
    Aub = np.zeros((len(R), n)); b = np.zeros(len(R))
    for k, (S, c, rhs) in enumerate(R):
        for j in S: Aub[k, j] = c
        b[k] = rhs
    rng = random.Random(f"lpsearch-{idx}")
    seen = set(); hits = 0
    for t in range(trials):
        mode = t % 3
        if mode == 0: w = [rng.randint(1, 5) for _ in range(n)]
        elif mode == 1: w = [rng.randint(0, 1) for _ in range(n)]
        else: w = [rng.randint(1, 20) for _ in range(n)]
        res = linprog(-np.array(w, float), A_ub=Aub, b_ub=b, bounds=[(0, None)] * n, method='highs-ds')
        x = res.x
        if all(min(abs(v), abs(v - 1)) < 1e-7 for v in x): continue
        ev = exact_vertex(n, R, x)
        if ev is None: print(f"trial {t}: fractional LP point, no exact rebuild"); continue
        xe, tight = ev
        key = tuple(xe)
        if key in seen: continue
        seen.add(key)
        # weight: sum of the tight rows (integer), as in lift.py
        W = [0] * n
        for (S, c, rhs) in tight:
            for j in S: W[j] += 1
        xd = {A[i]: xe[i] for i in range(n)}; wd = {A[i]: W[i] for i in range(n)}
        try:
            val, a = census.check_point(set(A), adj, xd, wd)
        except AssertionError:
            wd = {A[i]: w[i] for i in range(n)}
            try: val, a = census.check_point(set(A), adj, xd, wd)
            except AssertionError: print(f"trial {t}: exact point failed check_point"); continue
        hits += 1
        print(f"trial {t}: NOT h-perfect certificate w.x={val} > alpha_w={a}")
        print("  x =", {v: str(xd[v]) for v in A if xd[v]})
        print("  w =", {v: wd[v] for v in A if wd[v]})
        if hits >= 1: break
    print(f"trials={t+1} certified={hits}")

if __name__ == "__main__":
    main()
