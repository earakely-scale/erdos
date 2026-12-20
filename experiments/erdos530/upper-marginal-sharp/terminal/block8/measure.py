"""Measurement scratch for block 8 (10/6/final, final L=5 table final): times each stage of reach2.job's block 8."""
import sys, time, json, resource
from pathlib import Path
T = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(T), str(T.parents[1] / "terminal-census")]
import reach2_fast  # installs alpha_w_fast
import reach2, census
row, L1, table, L, t2 = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), sys.argv[5]
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
t0 = time.time()
S = reach2.setup(quiet=True)
tgt = S['targets'][row]; core = [reach2.Q * row + r for r in reach2.CORE]; marks = [reach2.Q * row + r for r in reach2.MARKS]
out, fate = reach2.traced_refine(S['C1'], tgt, L1, table, set(core) | set(marks))
C2 = sorted(set(out[2]) | out[0])
print(f"second reduction {time.time()-t0:.1f}s |C2|={len(C2)} rss {rss()}", flush=True)
t0 = time.time()
o2, f2 = reach2.traced_refine(C2, tgt, L, t2, set(core) & set(C2))
U, adj, F, E, _, st, nq2 = o2
print(f"final refine {time.time()-t0:.1f}s |U|={len(U)} |E|={len(E)} queries={st-1} four-sets={nq2} rss {rss()}", flush=True)
json.dump(dict(C2=C2, U=sorted(U), E=sorted(sorted(e) for e in E)), open(sys.argv[6], "w"))
t0 = time.time(); hs = census.holes(U, adj, 13); print(f"holes13 {time.time()-t0:.1f}s n={len(hs)}", flush=True)
comps = [c for c in census.components(U, adj) if len(c) > 1]
print("comps", [len(c) for c in comps], flush=True)
t0 = time.time()
for c in comps:
    At = census.atoms(c, adj); print(f"atoms {time.time()-t0:.1f}s sizes={sorted(len(a) for a in At)}", flush=True)
