"""Evidence only (NOT a proof): for seeded random small H and an edge xy of H, compare h-perfection of
G' = H with xy replaced by x-u-v-y and G = H with xy replaced by x-u-s-t-v-y (chain longer by 2), via hdd.dd."""
import sys, random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import hdd
def hp(sites, edges):
    A, adj, R, nh = hdd.rows_of(sites, edges)
    n = len(A)
    return all(all(x % r[n] == 0 for x in r[:n]) for r in hdd.dd(n, R, log=lambda s: None))
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
agree = dis = 0; stats = {}
for it in range(int(sys.argv[1])):
    n = rng.choice((4, 5, 5, 6, 6))
    E = [(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < rng.choice((0.4, 0.6, 0.8))]
    if not E: continue
    x, y = rng.choice(E); E0 = [e for e in E if e != (x, y)]
    u, v, s, t = n, n + 1, n + 2, n + 3
    Gp = (list(range(n + 2)), E0 + [(x, u), (u, v), (v, y)])
    G = (list(range(n + 4)), E0 + [(x, u), (u, s), (s, t), (t, v), (v, y)])
    deg = {}
    for a, b in Gp[1]: deg[a] = deg.get(a, 0) + 1; deg[b] = deg.get(b, 0) + 1
    if len(deg) < n + 2: continue
    a, b = hp(*Gp), hp(*G)
    stats[(a, b)] = stats.get((a, b), 0) + 1
    if a and not b: print("COUNTEREXAMPLE G' h-perfect, G not:", Gp, G, flush=True)
print("(hp(G'), hp(G)) counts:", stats)
