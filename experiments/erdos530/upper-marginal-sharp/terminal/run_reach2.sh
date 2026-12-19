#!/usr/bin/env bash
# Sweep driver for reach2.py: python3 -B reach2.py job ROW L1 TABLE for every (row, L1, table) in jobs order, 2 workers.
# Each job writes reach2_runs/<row>_<L1>_<table>.log and is skipped when that file already ends with its "end" line.
# Usage: ./run_reach2.sh [WORKERS] ; then ./run_reach2.sh assemble  (writes reach2.log in a fixed order; an unfinished
# job becomes one "open row=..." line, named on stderr)
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p reach2_runs
rows=$(python3 -B reach2.py setup | sed -n 's/^  common rows R ([0-9]*): \[\(.*\)\]$/\1/p' | tr -d ,)
[ -n "$rows" ] || { echo "no rows" >&2; exit 1; }
jobs() { for r in $rows; do for l in 3 4 5 6; do for t in ordinary final; do echo "$r $l $t"; done; done; done; }
if [ "${1:-}" = assemble ]; then
  { python3 -B reach2.py controls; python3 -B reach2.py setup
    jobs | while read -r r l t; do f="reach2_runs/${r}_${l}_${t}.log"
      if [ -f "$f" ] && tail -n1 "$f" | grep -qx "end row=$r L1=$l table=$t"; then cat "$f"
      else echo "open row=$r L1=$l table=$t: job not finished (resume: ./run_reach2.sh parts $r $l $t)"; echo "open job $f" >&2; fi; done
  } > reach2.log
  exit 0
fi
# ./run_reach2.sh parts ROW L1 TABLE: the same job in 11 blocks (reach2.py part ... K, K = 0..10), each kept in
# reach2_runs/parts/ with a stamp of the inputs (sha256 of reach2.py, reach.py, reach_fastrefine.py, the terminal-census .py files, and the args), so
# a job longer than one session resumes at its first missing block; the blocks are then joined into the job's log,
# byte-identical to `reach2.py job` (reach2.py job docstring). Delete reach2_runs/parts after the join.
if [ "${1:-}" = parts ]; then
  r=$2 l=$3 t=$4 f="reach2_runs/$2_$3_$4.log" d=reach2_runs/parts
  mkdir -p "$d"
  inputs=$( { sha256sum reach2.py reach.py reach_fastrefine.py ../../terminal-census/*.py; echo "$r $l $t"; } | sha256sum | cut -c1-64)
  [ -n "$inputs" ] || { echo "no input hash" >&2; exit 1; }
  for k in $(seq 0 10); do
    p="$d/${r}_${l}_${t}.$k"
    if [ -f "$p.out" ] && [ "$(cat "$p.stamp" 2>/dev/null)" = "$inputs" ]; then continue; fi
    rm -f "$p.out" "$p.stamp"
    python3 -B reach2.py part "$r" "$l" "$t" "$k" > "$p.tmp" 2>> reach2_time.log
    mv "$p.tmp" "$p.out" && echo "$inputs" > "$p.stamp"
  done
  for k in $(seq 0 10); do cat "$d/${r}_${l}_${t}.$k.out"; done > "$f.tmp"
  tail -n1 "$f.tmp" | grep -qx "end row=$r L1=$l table=$t" || { echo "joined $f lacks its end line" >&2; exit 1; }
  mv "$f.tmp" "$f"
  exit 0
fi
one() {
  local r=$1 l=$2 t=$3 f="reach2_runs/$1_$2_$3.log"
  if [ -f "$f" ] && tail -n1 "$f" | grep -qx "end row=$r L1=$l table=$t"; then return 0; fi
  python3 -B reach2.py job "$r" "$l" "$t" > "$f.tmp" 2>> reach2_time.log && mv "$f.tmp" "$f"
}
export -f one
# run order alternates the bottom and top rows of R (0, 23, 1, 22, ...); the log order is by row
order=$(python3 -B -c 'import sys; r = sys.argv[1:]; print(*[x for i in range((len(r) + 1) // 2) for x in dict.fromkeys((r[i], r[-1 - i]))])' $rows)
for r in $order; do for l in 3 6 4 5; do for t in ordinary final; do echo "$r $l $t"; done; done; done |
  xargs -P "${1:-2}" -L1 bash -c 'one $0 $1 $2'
