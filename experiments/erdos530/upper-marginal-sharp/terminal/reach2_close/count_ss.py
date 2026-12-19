import json, sys
from functools import lru_cache
G = json.load(open(sys.argv[1]))
for i, g in enumerate(G):
    adj = {v: set() for v in g["sites"]}
    for a, b in g["edges"]: adj[a].add(b); adj[b].add(a)
    order = sorted(adj)
    nb = {v: 0 for v in order}; pos = {v: k for k, v in enumerate(order)}
    m = {v: sum(1 << pos[u] for u in adj[v]) for v in order}
    @lru_cache(None)
    def cnt(mask):
        if mask == 0: return 1
        k = (mask & -mask).bit_length() - 1; v = order[k]
        return cnt(mask & ~(1 << k)) + cnt(mask & ~(1 << k) & ~m[v])
    n = len(order)
    c = cnt((1 << n) - 1) if n <= 40 else None
    print(i, f"{g['n']}/{g['m']}", "stable sets", c, flush=True)
    cnt.cache_clear()
