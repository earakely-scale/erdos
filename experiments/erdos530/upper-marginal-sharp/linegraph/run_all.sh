#!/usr/bin/env bash
# Reruns every check of NOTES.md and writes logs/<name>.log (each ends with its command line and rc).
# Standard-library python3 only. About 20 minutes on 4 cores (JOBS=4); the Bernstein runs dominate.
# Exits 1 if any check fails (after every log is written).
set -u
cd "$(dirname "$0")"; mkdir -p logs
JOBS=${JOBS:-4}
fail=0
run() { local name=$1; shift; local t0=$(date +%s); timeout 3600 python3 lg_check.py "$@" > logs/$name.log 2>&1; local rc=$?
        echo "[$name] rc=$rc $(( $(date +%s) - t0 ))s: python3 lg_check.py $*" | tee -a logs/$name.log; return $rc; }
export -f run
run gen gen || fail=1
run facets facets || fail=1
run record record --samples 1000 || fail=1
run rules rules --samples 1000 || fail=1
run bern_neg bern --only H5:m6#1 --samples 30 --neg || fail=1     # negative control: bound b - 1/10 must fail
# whole-box Bernstein certificates, one job per graph:
#   max-matching rules (C_max), every odd set with |S| >= 5;  max-weight rules (every rule), full odd set.
names=$(python3 -c 'import lg_check as L; print(" ".join(g[0] for g in L.tested_graphs() if not g[0].startswith("H5:m10")))')   # K5: cited (t-20fcb0df8f), not redone
{
  for g in $names; do echo "bern_max_${g//[:#+()]/_} bern --only $g --samples 300 --all-sets"; done
  for g in $names; do case $g in H5:*) echo "bern_wt_${g//[:#+()]/_} bern --only $g --samples 300 --weight";; esac; done
} | xargs -P "$JOBS" -L 1 bash -c 'run "$@"' _ || fail=1
grep -h "^\[" logs/*.log | sort > logs/summary.txt
echo "run_all: fail=$fail" | tee -a logs/summary.txt
exit $fail
