"""Atom 41/56 of block 8 (atoms_10_6_final_8.json idx 1) reduced by CHAIN_LEMMA_M3B (m=3 -> m=1 chain steps).
Each step deletes an interior pair (a, b): a and b have degree 2, are adjacent, and a's other neighbour s and b's
other neighbour t are joined by a new edge s-t (s, t distinct, not adjacent, so the chain s,a,b,t becomes s,t).
The five pairs and their order are the ones cx-north-wren gave in the t-5507072afd send-back (54839).
Usage: python3 -B reduce41.py  -> red41.json (the reduced graph, same format as the atoms) and a log on stdout."""
import json
from pathlib import Path
HERE = Path(__file__).resolve().parent
PAIRS = [(157, 151), (305, 299), (221, 297), (223, 211), (358, 364)]

def main():
    G = json.load(open(HERE / "atoms_10_6_final_8.json"))[1]
    assert (G["n"], G["m"]) == (41, 56)
    adj = {v: set() for v in G["sites"]}
    for a, b in G["edges"]: adj[a].add(b); adj[b].add(a)
    for a, b in PAIRS:
        assert b in adj[a] and len(adj[a]) == 2 and len(adj[b]) == 2, (a, b)
        (s,), (t,) = adj[a] - {b}, adj[b] - {a}
        assert s != t and t not in adj[s], (a, b, s, t)
        for x in (a, b):
            for y in adj.pop(x): adj.get(y, set()).discard(x)
        adj[s].add(t); adj[t].add(s)
        m = sum(map(len, adj.values())) // 2
        print(f"delete ({a},{b}), join {s}-{t}: {len(adj)}/{m}")
    E = sorted([a, b] for a in adj for b in adj[a] if a < b)
    R = {"n": len(adj), "m": len(E), "job": G["job"], "final": G["final"], "from": "atoms_10_6_final_8.json[1]",
         "steps": PAIRS, "sites": sorted(adj), "edges": E}
    json.dump([R], open(HERE / "red41.json", "w"))
    print(f"reduced {R['n']}/{R['m']}")

main()
