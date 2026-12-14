#!/usr/bin/env bash
# Reruns every all-rules search of README.md and writes logs/<name>.log. Needs python3 with numpy
# and scipy. Each log ends with its command line, exit code and wall time. About 6-10 min on one core.
# Pass log names (e.g. ./run_all.sh c5exact_C5 c5weighted_C5) to run only those.
set -u
cd "$(dirname "$0")"; mkdir -p logs
run() {
  local name=$1; shift
  if [ -n "$ONLY" ] && [[ " $ONLY " != *" $name "* ]]; then return; fi
  local t0=$(date +%s); env "$@" > logs/$name.log 2>&1
  echo "[$name] rc=$? $(( $(date +%s) - t0 ))s: $*" | tee -a logs/$name.log
}
ONLY="$*"
run c5exact_C5      timeout 900 python3 -B c5exact.py C5 20000
run c5exact_C7      timeout 1800 python3 -B c5exact.py C7 200000
run c5weighted_C5   timeout 900 python3 -B c5weighted.py C5 20000 2
run allrules_C5     timeout 900 python3 -B allrules.py 1 C5
run allrules_C7     timeout 900 python3 -B allrules.py 1 C7
run allrules_other  timeout 1800 python3 -B allrules.py 1 co-C7 petersen rand:7:0.5:1 rand:7:0.4:2 rand:8:0.45:3 rand:8:0.3:4
run allrules_cap08  CAP=0.8 timeout 1800 python3 -B allrules.py 1 C5 C7 co-C7 petersen rand:7:0.5:1 rand:8:0.45:3
run allrules_cap05  CAP=0.5 timeout 1800 python3 -B allrules.py 1 C5 C7 co-C7 petersen rand:7:0.5:1 rand:8:0.45:3
run odd_holes       timeout 300 python3 -B odd_holes.py C5 C7 co-C7 petersen rand:7:0.5:1 rand:7:0.4:2 rand:8:0.45:3 rand:8:0.3:4
