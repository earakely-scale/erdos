#!/bin/sh
# Heterogeneous near-pi = 1 test of (C_max) (t-26364b13f4; NOTES "Heterogeneous near pi = 1").
# Usage: ./run_near1_het.sh [small|n8|all] [OUT] [JOBS]   (python3 standard library only)
#   small: C5 regression, selftest, d = r = 1 reproduction of near1's n = 6, 7 records, and every direction up to
#          symmetry on C5 C7 W6 A7 (~15 s; committed log results/near1het_small.log)
#   n8:    50 random directions on each of the 3 207 searched n = 8 graphs and the 107 imperfect alpha = 2 graphs
#          with n = 8 (~5 500 CPU-s; committed log results/near1het_n8.log). Resumable: rerun the same command.
set -e
cd "$(dirname "$0")"
WHAT=${1:-small}; OUT=${2:-${TMPDIR:-/tmp}/near1het}; JOBS=${3:-4}
if [ "$WHAT" = small ] || [ "$WHAT" = all ]; then
  python3 -B near1_het.py --c5 --selftest 3 --reproduce 6 7 --small C5 C7 W6 A7
fi
if [ "$WHAT" = n8 ] || [ "$WHAT" = all ]; then
  python3 -B near1_het.py --searched 8 --alpha2 8 --dirs 50 --jobs "$JOBS" --resume \
    --cache "$OUT/tf" --facets "$OUT/near1het_facets.json.gz" --out "$OUT"
fi
echo "rc=0"
