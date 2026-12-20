"""Write the open atoms of one final graph of a reach2 job to JSON (open_graphs.json format: sites, edges), for
../reach2_close/hdd.py. The final graph is rebuilt exactly as reach2.job does (setup, second reduction, final refine;
untraced refine, which reach2.fate_check shows gives the same output), and its open atoms are those of
census.hperfect_report (atom_status None), with census.odd_antiholes replaced as in b8.py.
Usage: python3 -B atoms_b8.py ROW L1 TABLE L TABLE2 OUT.json"""
import json, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent), str(HERE.parents[2] / "terminal-census")]
import reach2_fast
import census, reach2, fast_anti
from reach_fastrefine import refine
census.odd_antiholes = fast_anti.odd_antiholes_conn

row, L1, t1, L, t2, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), sys.argv[5], sys.argv[6]
S = reach2.setup(quiet=True)
tgt = S['targets'][row]
U1, adj1, F1 = refine(S['C1'], tgt, L1, table=t1)[:3]
C2 = sorted(set(F1) | U1)
U, adj = refine(C2, tgt, L, table=t2)[:2]
out = []
for c in census.components(U, adj):
    if len(c) < 2: continue
    for A in census.atoms(c, adj):
        st, H, an = census.atom_status(A, adj)
        if st: continue
        Sb = census.sub(A, adj)
        edges = sorted(sorted((a, b)) for a in A for b in Sb[a] if a < b)
        out.append(dict(n=len(A), m=len(edges), job=f"{row}/{L1}/{t1}", final=f"L={L} {t2}", sites=sorted(A),
                        edges=edges, odd_holes=sorted(len(h) for h in H), antiholes=len(an)))
        print(f"open atom {len(out) - 1}: n={len(A)} m={len(edges)} odd holes {out[-1]['odd_holes']}")
Path(outp).write_text(json.dumps(out, separators=(',', ':')) + "\n")
