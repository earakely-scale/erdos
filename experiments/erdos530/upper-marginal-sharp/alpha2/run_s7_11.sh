#!/bin/sh
# Replay S7graphs11.md: the n <= 9 regression, the n = 11 survey for m <= 16 from the
# committed cache (resuming any missing run), the from-scratch rerun of 10 random graphs,
# and the list of the 32 graphs with m >= 17 with their measured runs (from the cache).
#   ./run_s7_11.sh [JOBS] [CACHE]
# CACHE defaults to a copy of logs/s7_graphs11.jsonl in $TMPDIR; pass an empty file
# (or a fresh path) to recompute every run with m <= 16 (about 2.6e4 CPU-s, see S7graphs11.md).
set -eu
cd "$(dirname "$0")"
JOBS=${1:-4}
OUT=${TMPDIR:-/tmp}/s7-11
mkdir -p "$OUT"
CACHE=${2:-$OUT/cache11.jsonl}
[ -n "${2:-}" ] || cp logs/s7_graphs11.jsonl "$CACHE"
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o "$OUT/s7-graphs"

echo "== n <= 9 regression against logs/s7_graphs.log (rows apart from cpu_s)"
python3 -IB s7_graphs.py survey "$OUT/s7-graphs" > "$OUT/regress9.log"
rows() { awk '$1 ~ /^[0-9]+$/ && NF == 11 { $11 = ""; print } /off-top/ { print }' "$1"; }
rows logs/s7_graphs.log > "$OUT/rows_ref"
rows "$OUT/regress9.log" > "$OUT/rows_new"
cmp "$OUT/rows_ref" "$OUT/rows_new"
echo "regression rows identical: $(wc -l < "$OUT/rows_new") lines"

echo "== n = 11, m <= 16 (cache $CACHE)"
python3 -IB s7_graphs.py survey "$OUT/s7-graphs" --max-n 11 --min-n 11 --max-m 16 \
    --jobs "$JOBS" --cache "$CACHE" --recheck 10 --seed 514
