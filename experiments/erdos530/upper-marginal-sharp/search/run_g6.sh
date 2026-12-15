#!/bin/sh
# One-command runner for n >= 9 from a graph6 file (nauty: `geng -c 10 > g10.g6`; geng -c already drops
# disconnected graphs). Streams the file, so memory stays small. Resumable: rerun the same command (same
# JOBS) after an interrupt; each shard continues after the last line index in its part file.
# Progress: OUTDIR/progress.log. Usage: ./run_g6.sh FILE.g6 [OUTDIR] [JOBS]   (python3 + numpy + scipy)
set -e
G6=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
OUT=${2:-results}; JOBS=${3:-1}
# BUDGET (environment, default 10): CPU seconds of the exact pass per graph before the certify fallback
# (cmax_search.py --budget); BUDGET=off runs every graph exactly (no fallback).
BUDGET=${BUDGET:-10}; BARG=""; [ "$BUDGET" = off ] || BARG="--budget $BUDGET"
case "$OUT" in /*) ;; *) OUT=$(pwd)/$OUT ;; esac
mkdir -p "$OUT"
cd "$(dirname "$0")"
i=0
while [ "$i" -lt "$JOBS" ]; do
  python3 -u cmax_search.py --graphs "$G6" --out "$OUT" --shard "$i/$JOBS" $BARG > "$OUT.shard$i.log" 2>&1 &
  i=$((i + 1))
done
wait
python3 summarize.py "$OUT"/results_"$(basename "$G6" .g6)".part*of"$JOBS".jsonl
