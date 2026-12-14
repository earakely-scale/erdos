"""Write ErdosSwarm/Erdos242Small.lean from gen.py's witnesses and template.lean.in.

usage: python3 mk.py witnesses.json out.lean NMAX [chunk]
The table must cover every n <= NMAX (840 * Q > NMAX); `cert` is split into defs of `chunk`
entries (default 60), since one long list literal hits Lean's maxRecDepth.
"""
import json
import os
import sys

rows = json.load(open(sys.argv[1]))
Q = len(rows)
NMAX = int(sys.argv[3])
CS = int(sys.argv[4]) if len(sys.argv) > 4 else 60
assert 840 * Q > NMAX
flat = [t for r in rows for t in r]
chunks = [flat[i:i + CS] for i in range(0, len(flat), CS)]
defs = []
for c, ch in enumerate(chunks):
    defs.append("/-- Entries %d to %d of `cert`. -/\ndef cert%d : List (ℕ × ℕ × ℕ) := [\n  "
                % (c * CS, c * CS + len(ch) - 1, c)
                + ",\n  ".join("(%d, %d, %d)" % tuple(t) for t in ch) + "]\n")
cat = " ++\n    ".join("cert%d" % c for c in range(len(chunks)))
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "template.lean.in")).read()
for k, v in [("@CHUNKS@", "\n".join(defs)), ("@CAT@", cat), ("@CS@", str(CS)), ("@Q@", str(Q)),
             ("@NMAX@", str(NMAX)), ("@LEN@", str(len(flat)))]:
    src = src.replace(k, v)
open(sys.argv[2], "w").write(src)
