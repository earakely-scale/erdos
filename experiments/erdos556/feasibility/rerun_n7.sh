#!/bin/sh
# Reviewer rerun of the n = 7 measurements of NOTES.md §3 (about 15 minutes on 4 shared vCPUs).
# Needs python3 and cadical on PATH. Logs go to $OUT (default: a fresh folder in $TMPDIR).
set -e
dir=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/rerun_n7.XXXXXX")}
mkdir -p "$OUT"
echo "logs in $OUT"
# 1. The Bondy-Erdos colouring of K_24 (and K_32 for n = 9) has no monochromatic C_7 (C_9).
python3 -B "$dir/construction.py" 7 9 > "$OUT/construction.log" 2>&1
# 2. SAT side: a C_7-free colouring of K_16 in the construction's cube (8,4,3) (1-3 minutes;
#    the program re-checks the colouring by exhaustive search before reporting SAT).
python3 -B "$dir/cegar.py" 7 16 --maxdeg --lex --only 8,4,3 --cap 1000 --timeout 300 > "$OUT/sat_n7_m16.log" 2>&1
# 3. UNSAT side: the cube (24,0,0) of K_25 (vertex 0 monochromatic), lazy, 600 s limit.
#    Expected: TIMEOUT after about 80 rounds (NOTES.md §3), i.e. not refuted.
python3 -B "$dir/cegar.py" 7 25 --maxdeg --lex --only 24,0,0 --cap 1000 --timeout 600 > "$OUT/unsat_n7_m25.log" 2>&1
tail -n 2 "$OUT"/*.log
