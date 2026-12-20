"""Clique-cutset decomposition (cut vertices and separating edges) of the gstar.json graphs. Stdlib only.

Usage: python3 -B cutset.py gstar.json pieces.json
For each graph it splits recursively on the first clique cutset S of size 1 or 2 (sorted order) whose removal
disconnects the graph, keeping S in every piece: the pieces are the induced graphs G[C ∪ S] over the components C of
G - S. The graph is the clique sum of its pieces (they meet in the clique S and no edge joins private vertices), so by
SINGLE_PAIR.md "Clique sums" it is h-perfect iff every piece is (the converse because pieces are induced subgraphs).
pieces.json lists every final piece as {"src": graph index, "sites", "edges"} for reach2_close/hdd.py."""
import sys, json

def comps(V, adj):
    seen, out = set(), []
    for s in sorted(V):
        if s in seen: continue
        st, c = [s], {s}
        seen.add(s)
        while st:
            x = st.pop()
            for y in adj[x]:
                if y in V and y not in seen: seen.add(y); c.add(y); st.append(y)
        out.append(c)
    return out

def find_cut(V, adj):
    if len(comps(V, adj)) > 1: return ()
    for v in sorted(V):
        if len(comps(V - {v}, adj)) > 1: return (v,)
    for u in sorted(V):
        for w in sorted(adj[u] & V):
            if u < w and len(comps(V - {u, w}, adj)) > 1: return (u, w)
    return None

def decompose(V, adj, log, depth=0):
    S = find_cut(V, adj)
    if S is None: return [V]
    log(f"{'  ' * depth}split {len(V)} vertices on {list(S)} -> " + ", ".join(
        str(len(C) + len(S)) for C in comps(V - set(S), adj)))
    out = []
    for C in comps(V - set(S), adj):
        out += decompose(C | set(S), adj, log, depth + 1)
    return out

if __name__ == "__main__":
    Gs = json.load(open(sys.argv[1]))
    pieces = []
    for gi, G in enumerate(Gs):
        adj = {v: set() for v in G["sites"]}
        for a, b in G["edges"]: adj[a].add(b); adj[b].add(a)
        print(f"graph {gi}: {len(G['sites'])}/{len(G['edges'])}")
        P = decompose(set(G["sites"]), adj, lambda s: print("  " + s))
        for V in P:
            E = sorted([a, b] for a, b in G["edges"] if a in V and b in V)
            pieces.append({"src": gi, "sites": sorted(V), "edges": E})
            print(f"  piece {len(pieces) - 1}: {len(V)}/{len(E)}")
        assert sum(len(p["edges"]) for p in pieces if p["src"] == gi) >= len(G["edges"])
        covered = {tuple(sorted(e)) for p in pieces if p["src"] == gi for e in p["edges"]}
        assert covered == {tuple(sorted(e)) for e in G["edges"]}, "every edge lies in some piece"
    json.dump(pieces, open(sys.argv[2], "w"))
