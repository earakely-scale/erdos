"""Lift fractional vertices of the chain-reduced graph to the original atom and certify NOT h-perfect there with
census.check_point (alpha_w by reach2_atoms_ckpt.alpha_w_fast patched in, = census.alpha_w by its selftest).
Lift: undo the reductions in reverse; a removed pair (b, c) between a and d gets x_b = 1 - x_a, x_c = x_a.
Weight: w = sum of the clique/hole rows of the ORIGINAL atom tight at the lifted x (integer)."""
import json, sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import hdd, census
T = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(T))
import reach2_atoms_ckpt as RC
census.alpha_w = RC.alpha_w_fast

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

G = json.load(open(sys.argv[1]))
for i in map(int, sys.argv[2:]):
    g = G[i]
    S, E, steps = reduce_log(g["sites"], [tuple(e) for e in g["edges"]])
    A, adj, R, nh = hdd.rows_of(S, E)
    n = len(A)
    rays = hdd.dd(n, R, log=lambda s: None)
    frac = [r for r in rays if any(x % r[n] for x in r[:n])]
    sites = sorted(g["sites"]); oadj = {v: set() for v in sites}
    for a, b in g["edges"]: oadj[a].add(b); oadj[b].add(a)
    Sx = census.sub(sites, oadj)
    st, H, an = census.atom_status(set(sites), Sx)
    rows = [sorted(K) for K in census.max_cliques(sites, Sx) if len(K) >= 2]
    rhs = [Fraction(1)] * len(rows) + [Fraction(len(h) - 1, 2) for h in H]
    rows += [sorted(h) for h in H]
    done = None
    for r in frac:
        x = {v: Fraction(r[k], r[n]) for k, v in enumerate(A)}
        for a, b, c, d in reversed(steps):
            x[b] = 1 - x[a]; x[c] = x[a]
        w = {v: 0 for v in sites}
        for row, b in zip(rows, rhs):
            if sum(x[v] for v in row) == b:
                for v in row: w[v] += 1
        val = sum(w[v] * x[v] for v in sites)
        if val > census.alpha_w(sites, Sx, w):
            v2, alpha = census.check_point(set(sites), oadj, x, w)
            done = (x, w, v2, alpha); break
    if done:
        x, w, v2, alpha = done
        print(f"idx {i} {g['n']}/{g['m']}: -> NOT h-perfect: lifted chain-reduced vertex on {len(sites)} sites {sites}, "
              f"x=({','.join(str(x[v]) for v in sites)}) w={[w[v] for v in sites]} w.x={v2} > alpha_w={alpha} [exact computation]")
    else:
        print(f"idx {i}: no lifted fractional vertex certified ({len(frac)} tried)")
