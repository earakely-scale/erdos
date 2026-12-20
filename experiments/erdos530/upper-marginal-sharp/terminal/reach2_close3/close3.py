"""REACH2_CLOSE3 step 1: chain shortening of open_graphs idx 3 (30/41) and idx 8 (139/153), logging the chain
length m (interior degree-2 vertices of the maximal chain) of every step.
Phase 1 ("star"): shorten by 2 every maximal chain with m >= 3 and ends s != t, until none is left. Each such step
is G <-> G' for h-perfection (CHAIN_LEMMA.md converse, CHAIN_LEMMA_M3B.md forward at m = 3, CHAIN_LEMMA forward at
m >= 4). Chain lengths of different chains do not interact (ends keep their degree), so the order does not matter
and every chain ends with m mod 2 + 2*(m even) ... i.e. 1 (m odd) or 2 (m even) interior vertices: G*.
Phase 2 ("starstar"): further shorten m = 2 chains with u != v, uv not an edge (converse only, as in
reach2_close2/shorten.py): G**. Only a NOT verdict on G** transfers back.
Usage: python3 -B close3.py ../reach2_close/open_graphs.json OUT.json   (prints the step log)"""
import sys, json

def adjacency(sites, edges):
    adj = {v: set() for v in sites}
    for a, b in edges:
        assert a != b and b not in adj[a]
        adj[a].add(b); adj[b].add(a)
    return adj

def chains(adj):
    """Maximal chains: (s, [interior...], t) with every interior vertex of degree 2, s, t of degree != 2.
    Cycles made only of degree-2 vertices are reported as (None, cycle, None)."""
    seen, out = set(), []
    for v in sorted(adj):
        if len(adj[v]) != 2 or v in seen: continue
        ends, parts = [], []
        for nb in sorted(adj[v]):
            prev, cur, part = v, nb, []
            while len(adj[cur]) == 2 and cur != v:
                part.append(cur); prev, cur = cur, next(iter(adj[cur] - {prev}))
            if cur == v: break
            ends.append(cur); parts.append(part)
        if len(ends) < 2:
            cyc = [v] + parts[0] if parts else [v]
            seen.update(cyc); out.append((None, sorted(cyc), None)); continue
        inner = list(reversed(parts[0])) + [v] + parts[1]
        seen.update(inner); out.append((ends[0], inner, ends[1]))
    return out

def step(adj, s, inner, t):
    """Remove inner[0], inner[1] (two adjacent interior vertices next to s) and join s to inner[2] (or t)."""
    a, b = inner[0], inner[1]
    nxt = inner[2] if len(inner) > 2 else t
    for z in (a, b):
        for y in adj[z]: adj[y].discard(z)
        del adj[z]
    assert nxt not in adj[s] and nxt != s, "G' not simple"
    adj[s].add(nxt); adj[nxt].add(s)
    return (s, a, b, nxt)

def run(sites, edges, phase2):
    adj = adjacency(sites, edges); log = []
    while True:
        cand = [(s, c, t) for s, c, t in chains(adj) if s is not None and s != t and len(c) >= 3]
        if not cand: break
        s, c, t = cand[0]
        log.append((len(c), s, t) + step(adj, s, c, t)[1:3])
    if phase2:
        while True:
            cand = [(s, c, t) for s, c, t in chains(adj)
                    if s is not None and s != t and len(c) == 2 and t not in adj[s]]
            if not cand: break
            s, c, t = cand[0]
            log.append((len(c), s, t) + step(adj, s, c, t)[1:3])
    S = sorted(adj); E = sorted({(min(a, b), max(a, b)) for a in adj for b in adj[a]})
    return S, E, log, chains(adj)

if __name__ == "__main__":
    G = json.load(open(sys.argv[1])); out = []
    for i in (3, 8):
        g = G[i]
        ch = chains(adjacency(g["sites"], [tuple(e) for e in g["edges"]]))
        print(f"idx {i}: {len(g['sites'])}/{len(g['edges'])}; chain lengths m (s,t) of the original:",
              sorted((len(c), s == t if s is not None else 'cycle') for s, c, t in ch))
        for name, ph2 in (("star", False), ("starstar", True)):
            S, E, log, rest = run(g["sites"], [tuple(e) for e in g["edges"]], ph2)
            print(f"  G{'*' if not ph2 else '**'}: {len(S)}/{len(E)} after {len(log)} steps;"
                  f" remaining chain lengths {sorted(len(c) for s, c, t in rest)}")
            for k, (m, s, t, a, b) in enumerate(log):
                print(f"    step {k}: m={m} chain {s}..{t} remove {a},{b} [{'H<->' if m >= 3 else 'converse only'}]")
            out.append({"from": i, "kind": name, "sites": S, "edges": [list(e) for e in E],
                        "steps": [list(x) for x in log]})
    json.dump(out, open(sys.argv[2], "w"))
