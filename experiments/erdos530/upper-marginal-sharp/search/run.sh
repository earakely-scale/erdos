#!/bin/sh
# One-command runner for the (C_max) search. Resumable: rerun the same command after an interrupt;
# graphs already in OUTDIR/results_n<N>*.jsonl are skipped. Progress: OUTDIR/progress.log.
# Usage: ./run.sh NMIN NMAX [OUTDIR] [JOBS]   (needs python3 with numpy and scipy only)
# JOBS > 1 runs that many shards in parallel (graph index mod JOBS), one results file per shard.
set -e
cd "$(dirname "$0")"
NMIN=${1:-5}; NMAX=${2:-6}; OUT=${3:-results}; JOBS=${4:-1}
# BUDGET (environment, default 10): CPU seconds of the exact pass per graph before the certify fallback
# (cmax_search.py --budget); BUDGET=off runs every graph exactly (no fallback).
BUDGET=${BUDGET:-10}; BARG=""; [ "$BUDGET" = off ] || BARG="--budget $BUDGET"
for n in $(seq "$NMIN" "$NMAX"); do
  if [ "$JOBS" -le 1 ]; then
    python3 -u cmax_search.py --nmin "$n" --nmax "$n" --out "$OUT" $BARG
  else
    i=0; while [ "$i" -lt "$JOBS" ]; do
      python3 -u cmax_search.py --nmin "$n" --nmax "$n" --out "$OUT" --shard "$i/$JOBS" $BARG > "$OUT.shard$i.n$n.log" 2>&1 &
      i=$((i + 1)); done
    wait
  fi
  python3 summarize.py "$OUT"/results_n"$n"*.jsonl
done
