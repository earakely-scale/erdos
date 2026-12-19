import json, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import hdd, chain_reduce
G = json.load(open(sys.argv[1]))
for i in map(int, sys.argv[2:]):
    t0 = time.time()
    S, E = chain_reduce.reduce(G[i]["sites"], [tuple(e) for e in G[i]["edges"]])
    A, adj, R, nh = hdd.rows_of(S, E)
    n = len(A)
    rays = hdd.dd(n, R, log=lambda s: None)
    frac = [r for r in rays if any(x % r[n] for x in r[:n])]
    print(f"idx {i} {G[i]['n']}/{G[i]['m']} reduced {n}/{len(E)} ({(G[i]['n'] - n) // 2} chain shortenings, each on a chain of >= 4 interior degree-2 vertices): {len(R)-nh} clique rows, {nh} hole rows; vertices {len(rays)}, fractional {len(frac)}; ", flush=True)
    print(f"time idx {i} {time.time()-t0:.1f}s", file=sys.stderr)
    if frac:
        r = frac[0]; print("  frac vertex", [f"{x}/{r[n]}" for x in r[:n]], "sites", A)
