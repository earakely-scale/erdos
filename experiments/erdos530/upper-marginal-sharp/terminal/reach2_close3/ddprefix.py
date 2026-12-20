"""Deterministic row-bounded run of the global DD in reach2_close/hdd.py (unchanged, imported by path).

Usage: python3 -B ddprefix.py gstar.json IDX ROWS
Runs hdd.dd on graph IDX and stops right after row ROWS has finished. The output (stdout) is the header line plus the
progress lines "row k/N size s: rays r" for k = 0..ROWS. It contains no timing, so it is byte-identical on every host;
only how long it takes depends on the host. The timed runs dd_I.err / try1/dd_I.err are prefixes of the same stream."""
import sys, json
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "reach2_close"))
import hdd

class Done(Exception): pass

G = json.load(open(sys.argv[1]))[int(sys.argv[2])]
stop = int(sys.argv[3])
A, adj, R, nh = hdd.rows_of(G["sites"], G["edges"])
print(f"graph n={len(A)} m={len(G['edges'])}: {len(R) - nh} clique rows, {nh} odd-hole rows", flush=True)

def log(s):
    print(s, flush=True)
    if s.startswith(f"  row {stop}/"): raise Done

try:
    hdd.dd(len(A), R, log=log)
    print("DD complete (ROWS >= number of rows)")
except Done:
    print(f"stopped after row {stop}/{len(R)}")
