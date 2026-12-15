#!/bin/sh
# Reruns every check of NOTES.md; each log ends with its command line and exit code.
# Python part about 36 min at load 7-11 (longer at higher load), split_full part about 12 min, on 4 cores;
# the omega_* logs (OMEGA.md) about 20 min more at load ~13.
# With arguments, runs only the named logs (e.g. ./run_all.sh c7_rules.log full11.log).
# Exits 1 if any child exits nonzero or two digests differ (every log is still written first).
cd "$(dirname "$0")"
C=../cmax/logs
fail=0
sel() { [ -z "$ONLY" ] && return 0; case " $ONLY " in *" $1 "*) return 0;; esac; return 1; }
ONLY="$*"
run() { log=$1; shift; sel $log || return 0
  python3 "$@" > logs/$log 2>&1; rc=$?; echo "\$ python3 $*" >> logs/$log; echo "rc=$rc" >> logs/$log
  echo "$log rc=$rc"; [ $rc -eq 0 ] || fail=1; }
# split_full: the same weight vectors as split_check.py --random (read from --dump-weights), every
# pattern, every split, every lemma on every rule.
TMP=$(mktemp -d); trap 'rm -rf "$TMP"' EXIT
cc -O2 -pthread -o "$TMP/split_full" split_full.c || { echo "cc failed"; exit 1; }
full() { log=$1; n=$2; m=$3; seed=$4; sel $log || return 0
  python3 split_check.py $n --random $m --seed $seed --dump-weights > "$TMP/w" 2> logs/$log; rc=$?
  if [ $rc -eq 0 ]; then "$TMP/split_full" $n --jobs 4 < "$TMP/w" > logs/$log 2>&1; rc=$?; fi
  echo "\$ python3 split_check.py $n --random $m --seed $seed --dump-weights | split_full $n --jobs 4" >> logs/$log
  echo "rc=$rc" >> logs/$log; echo "$log rc=$rc"; [ $rc -eq 0 ] || fail=1; }
same() { sel $1 || sel $2 || return 0
  d1=$(grep -o 'digest fnv1a64 [0-9a-f]*' logs/$1); d2=$(grep -o 'digest fnv1a64 [0-9a-f]*' logs/$2)
  if [ -n "$d1" ] && [ "$d1" = "$d2" ]; then echo "digest $1 = $2: $d1"; else echo "DIGEST MISMATCH $1 / $2"; fail=1; fi; }

run c5_rules.log split_check.py 5 --rules $C/rules5.json --weights rules5_weights.json --expect-fail 2
run c7_rules.log split_check.py 7 --rules $C/rules7.json --weights rules7_weights.json
run c7_random.log split_check.py 7 --random 3000 --seed 7 --digest
run c9_random.log split_check.py 9 --random 10000 --seed 9 --lemma-every 10
run c11_random_rv.log split_check.py 11 --random 10000 --seed 11 --patterns rv --lemma-every 10
run c11_random_all.log split_check.py 11 --random 300 --seed 111 --lemma-every 10 --digest
full full7.log 7 3000 7
full full9.log 9 10000 9
full full11.log 11 10000 11
full full11_300.log 11 300 111
# OMEGA.md (t-c87780d955): Lemma W, Theorems P1-P3, split by split; the negative control must fail.
neg() { log=$1; shift; sel $log || return 0
  python3 "$@" > logs/$log 2>&1; rc=$?; echo "\$ python3 $*" >> logs/$log; echo "rc=$rc (expected 1)" >> logs/$log
  echo "$log rc=$rc (expected 1)"; [ $rc -eq 1 ] || fail=1; }
run omega_c5_classes.log omega_check.py 5 --rules $C/rules5.json --weights rules5_weights.json
run omega_c7_classes.log omega_check.py 7 --rules $C/rules7.json --weights rules7_weights.json
neg omega_c7_negative.log omega_check.py 7 --rules $C/rules7.json --weights rules7_weights.json --negative-control
run omega_c9_random.log omega_check.py 9 --random 1000 --seed 9 --jobs 3
run omega_c11_random.log omega_check.py 11 --random 1000 --seed 11 --jobs 3
run omega_c13_random.log omega_check.py 13 --random 30 --seed 13 --jobs 3
run omega4.log -ISB omega4_check.py
neg omega4_c5_negative.log -ISB omega4_check.py --negative-control
if sel omega4_c5_negative.log; then
  grep -qx 'EXPECTED FAILURE: all 12 classes checked, four violations of the proposed C5 base' \
    logs/omega4_c5_negative.log || fail=1
fi
if sel omega4_census.log; then
  (
    set -e
    c++ -std=c++20 -O3 -Wall -Wextra -pedantic omega4_census.cpp -o "$TMP/omega4_census"
    "$TMP/omega4_census" cycle 13
    "$TMP/omega4_census" cycle 15
    "$TMP/omega4_census" path 14
    "$TMP/omega4_census" windows
  ) >logs/omega4_census.log 2>&1
  rc=$?
  echo '$ sh run_all.sh omega4_census.log' >>logs/omega4_census.log
  echo "rc=$rc" >>logs/omega4_census.log
  echo "omega4_census.log rc=$rc"
  [ "$rc" -eq 0 ] || fail=1
fi
run omega4_replay.log -ISB omega4_replay.py
same c7_random.log full7.log
same c11_random_all.log full11_300.log
if [ $fail -eq 0 ]; then echo "ALL RUNS PASSED"; else echo "SOME RUN FAILED"; exit 1; fi
