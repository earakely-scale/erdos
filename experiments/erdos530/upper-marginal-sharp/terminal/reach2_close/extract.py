import sys, json
from pathlib import Path
T = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(T), str(T.parents[1]/"terminal-census")]
import reach2_open as RO
dec = RO.decided(T/"reach2_open_sub14.log") | RO.decided(T/"reach2_open_clip15.log") | RO.decided(T/"reach2_open_subB14.log")
out = {}
for log in ["reach2_atoms.log", "reach2_atoms_b.log"]:
    for head, k, pre, sites, edges in RO.open_atoms(T/log):
        key = f"{head} atom {k}"
        if key in dec: continue
        g = (tuple(sites), tuple(map(tuple, edges)))
        gk = json.dumps(g)
        out.setdefault(gk, []).append(key)
res = []
for gk, keys in out.items():
    s, e = json.loads(gk)
    deg = {v: 0 for v in s}
    for a, b in e: deg[a] += 1; deg[b] += 1
    adj = {v: set() for v in s}
    for a, b in e: adj[a].add(b); adj[b].add(a)
    tri = sum(1 for a, b in e for c in adj[a] & adj[b]) // 3
    res.append({"n": len(s), "m": len(e), "tri": tri, "deg2": sum(d == 2 for d in deg.values()), "keys": keys, "sites": s, "edges": e})
    print(len(s), len(e), "tri", tri, "deg2", res[-1]["deg2"], "copies", len(keys))
json.dump(res, open(Path(__file__).resolve().parent/"open_graphs.json", "w"))
