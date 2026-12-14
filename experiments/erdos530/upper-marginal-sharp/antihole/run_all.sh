#!/usr/bin/env bash
# Reruns every check of NOTES.md and writes logs/<name>.log (each ends with its command line, rc and wall time).
# Needs python3 with numpy and scipy (scipy only for the LP feasibility in enum_rules_g.py; every leaf and every
# pruned branch it returns is re-checked in exact rationals). One core. Times at load ~7 on a 4-core host:
# the W6 enumeration takes about 8 minutes, A5 seconds, stab_check.py A7 seconds.
# Any failed positive stage stops the run with exit status 1. A negative control passes only with rc=1 and a
# reported corner violation (so an exception cannot count as success). Exit status 0 means every stage passed.
# Usage: ./run_all.sh  (A5, W6 and Lemma 2a for A7)    ./run_all.sh W6  (only the wheel)
set -u
cd "$(dirname "$0")"; mkdir -p logs
run() { local name=$1; shift; local t0=$(date +%s); timeout 3600 python3 -B "$@" > logs/$name.log 2>&1; local rc=$?; echo "[$name] rc=$rc $(( $(date +%s) - t0 ))s: python3 -B $*" | tee -a logs/$name.log; return $rc; }
pos() { run "$@" || { echo "FAILED: $1 (see logs/$1.log)"; exit 1; }; }
neg() { run "$@"; local rc=$?; if [ $rc -ne 1 ] || ! grep -q "corner violation" logs/$1.log; then echo "FAILED: negative control $1 (rc=$rc; expected rc=1 with a corner violation)"; exit 1; fi; echo "[$1] negative control failed as expected"; }
for G in ${@:-A5 W6}; do
  pos stab_$G      stab_check.py $G
  pos enum_$G      enum_rules_g.py $G logs/rules_$G.json
  pos bern_$G      bern_check_g.py $G logs/rules_$G.json
done
# Lemma 2a (STAB of the 7-antihole) is cheap, so the default run includes it
[ $# -eq 0 ] && pos stab_A7 stab_check.py A7
# negative control: expected rc=1 and "NOT ALL VERIFIED" (a genuine violation at a box corner)
case " ${@:-A5 W6} " in *" W6 "*) neg bern_W6_neg bern_check_g.py W6 logs/rules_W6.json 19/10;; esac
echo "ALL STAGES PASSED"
exit 0
