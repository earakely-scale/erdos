"""REACH2_OPEN.md, odd-K4 screen (diagnostic; it closed nothing). For each atom (sites=/edges= lines of a reach2_open or
reach2_atoms log) with at most MAXCHAINS degree-2 chains in its 2-core, search every subset of chains for a K4 subdivision
whose 4 triangles are odd circuits (an odd-K4 subgraph); print the first one found.
Usage: python3 -B reach2_oddk4.py LOG MAXCHAINS"""
import ast, sys
from collections import defaultdict
from itertools import combinations
def chains(sites, edges):
    adj = defaultdict(set)
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    V = set(sites); ch = True
    while ch:
        ch = False
        for v in list(V):
            if len(adj[v] & V) <= 1: V.discard(v); ch = True
    B = {v for v in V if len(adj[v] & V) >= 3}
    out, used = [], set()
    for u in B:
        for w in adj[u] & V:
            if (u, w) in used: continue
            path = [u, w]
            while path[-1] not in B:
                nxt = [y for y in adj[path[-1]] & V if y != path[-2]]
                path.append(nxt[0])
            used.add((path[-1], path[-2])); used.add((u, w))
            if path[-1] != u: out.append((u, path[-1], len(path) - 1))
    return B, out
def odd_k4(sites, edges):
    B, C = chains(sites, edges)
    m = len(C); found = 0
    for mask in range(1, 1 << m):
        S = [C[i] for i in range(m) if mask >> i & 1]
        if len(S) < 6: continue
        deg = defaultdict(int)
        for u, v, _ in S: deg[u] += 1; deg[v] += 1
        if any(d not in (2, 3) for d in deg.values()): continue
        br = [v for v, d in deg.items() if d == 3]
        if len(br) != 4 or len(S) != len(deg) + 2: continue
        # suppress degree-2: walk from each branch vertex
        nb = defaultdict(list)
        for u, v, l in S: nb[u].append((v, l)); nb[v].append((u, l))
        P = {}
        ok = True
        for b in br:
            for (y, l) in nb[b]:
                prev, cur, L = b, y, l
                seen = 0
                while deg[cur] == 2:
                    (a1, l1), (a2, l2) = nb[cur]
                    # pick the continuation not equal to the edge we came by (handle parallel by count)
                    if a1 == prev and not (a2 == prev and False): nxt, ln = a2, l2
                    else: nxt, ln = a1, l1
                    prev, cur, L = cur, nxt, L + ln
                    seen += 1
                    if seen > 10**6: ok = False; break
                if cur == b: ok = False; break
                P.setdefault(frozenset((b, cur)), set()).add(L)
        if not ok or len(P) != 6 or any(len(s) != 1 for s in P.values()): continue
        Lp = {k: next(iter(s)) for k, s in P.items()}
        if all((Lp[frozenset((a, b))] + Lp[frozenset((b, c))] + Lp[frozenset((a, c))]) % 2 for a, b, c in combinations(br, 3)):
            return True, m, (br, Lp)
    return False, m, None
lines = open(sys.argv[1]).read().splitlines()
for i, ln in enumerate(lines):
    if ln.strip().startswith("sites="):
        s = ast.literal_eval(ln.split("=",1)[1]); e = ast.literal_eval(lines[i+1].split("=",1)[1])
        B, C = chains(s, e)
        if len(C) > int(sys.argv[2]): print(len(s), len(e), "skip chains", len(C)); continue
        r = odd_k4(s, e)
        print(len(s), len(e), "chains", r[1], "odd-K4 subgraph:", r[0], r[2] if r[0] else "", flush=True)
