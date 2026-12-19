"""Shorten every maximal chain of k >= 4 interior degree-2 vertices to k - 2*floor((k-2)/2) (2 or 3) interior vertices.
Returns reduced (sites, edges). Cycles made only of degree-2 vertices are left alone."""
import json, sys
def reduce(sites, edges):
    adj = {v: set() for v in sites}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    changed = True
    while changed:
        changed = False
        for v in sorted(adj):
            if len(adj[v]) != 2: continue
            # grow maximal chain through v
            chain = [v]; ends = []
            for nb in sorted(adj[v]):
                prev, cur, part = v, nb, []
                while len(adj[cur]) == 2 and cur != v:
                    part.append(cur); nxt = next(iter(adj[cur] - {prev})); prev, cur = cur, nxt
                if cur == v: break
                ends.append((part, cur))
            if len(ends) < 2: continue
            (p1, e1), (p2, e2) = ends
            inner = list(reversed(p1)) + [v] + p2
            if len(inner) >= 4:
                a, b = inner[0], inner[1]   # remove inner[1], inner[2]; connect inner[0]-inner[3]
                c, d = inner[2], inner[3]
                for z in (b, c):
                    for y in adj[z]: adj[y].discard(z)
                    del adj[z]
                adj[a].add(d); adj[d].add(a); changed = True
                break
    S = sorted(adj); E = sorted({(min(a, b), max(a, b)) for a in adj for b in adj[a]})
    return S, E
if __name__ == "__main__":
    G = json.load(open(sys.argv[1]))
    for i, g in enumerate(G):
        S, E = reduce(g["sites"], [tuple(e) for e in g["edges"]])
        print(i, f"{g['n']}/{g['m']} -> {len(S)}/{len(E)}")
