"""Shorten degree-2 pairs to a fixpoint using the CHAIN_LEMMA converse [paper proof, t-ef5c43f6a2]: if a~b both have
degree 2, u~a, v~b, u != v and uv not in E, then G h-perfect => G' = G - {a,b} + uv h-perfect. So any NOT
certificate on the shortened graph implies G is NOT (and must then be lifted and rechecked on G).
Usage: python3 -B shorten.py open_graphs.json OUT.json IDX..."""
import sys, json
def shorten(sites, edges):
    adj = {v: set() for v in sites}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    steps = []
    while True:
        done = False
        for a in sorted(adj):
            if len(adj[a]) != 2: continue
            for b in sorted(adj[a]):
                if len(adj[b]) != 2: continue
                u = next(iter(adj[a] - {b})); v = next(iter(adj[b] - {a}))
                if u == v or v in adj[u]: continue
                for z in (a, b):
                    for y in adj[z]: adj[y].discard(z)
                    del adj[z]
                adj[u].add(v); adj[v].add(u); steps.append((u, a, b, v)); done = True; break
            if done: break
        if not done: break
    return sorted(adj), sorted({(min(a, b), max(a, b)) for a in adj for b in adj[a]}), steps
gs = json.load(open(sys.argv[1])); out = []
for i in map(int, sys.argv[3:]):
    S, E, st = shorten(gs[i]["sites"], [tuple(e) for e in gs[i]["edges"]])
    print(f"idx {i}: {len(gs[i]['sites'])}/{len(gs[i]['edges'])} -> {len(S)}/{len(E)} after {len(st)} shortenings")
    out.append({"from": i, "sites": S, "edges": [list(e) for e in E], "steps": st})
json.dump(out, open(sys.argv[2], "w"))
