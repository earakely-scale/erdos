"""Count stable sets of each graph in a json list (a size estimate: an H verdict by DD enumerates them all).
Branch on a max-degree vertex, split into connected components, memoize. Usage: python3 -B ss.py FILE.json"""
import sys, json
from functools import lru_cache
for k, g in enumerate(json.load(open(sys.argv[1]))):
    adj = {v: frozenset() for v in g["sites"]}
    for a, b in g["edges"]: adj[a] |= {b}; adj[b] |= {a}
    @lru_cache(maxsize=None)
    def cnt(rem):
        if not rem: return 1
        start = min(rem); seen = {start}; st = [start]
        while st:
            x = st.pop()
            for y in adj[x] & rem - seen: seen.add(y); st.append(y)
        if len(seen) < len(rem): return cnt(frozenset(seen)) * cnt(rem - seen)
        v = max(sorted(rem), key=lambda u: len(adj[u] & rem))
        return cnt(rem - {v}) + cnt(rem - {v} - adj[v])
    print(k, g["from"], g["kind"], f"{len(g['sites'])}/{len(g['edges'])}", "stable sets", cnt(frozenset(g["sites"])))
