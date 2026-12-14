#!/usr/bin/env bash
# Reruns every check of NOTES.md and writes logs/<name>.log (each ends with its command line and rc).
# Needs python3 with numpy and scipy (scipy only for the LP feasibility in enum_rules.py).
# Total about 7 minutes on one core (the C7 enumeration with exact certificates takes about 5).
set -u
cd "$(dirname "$0")"; mkdir -p logs
run() { local name=$1; shift; local t0=$(date +%s); timeout 1800 python3 "$@" > logs/$name.log 2>&1; echo "[$name] rc=$? $(( $(date +%s) - t0 ))s: python3 $*" | tee -a logs/$name.log; }
run stab_facets5 stab_facets.py 5
run stab_facets7 stab_facets.py 7
run enum5        enum_rules.py 5 logs/rules5.json
run bern5        bern_check.py 5 logs/rules5.json
run bern5_neg    bern_check.py 5 logs/rules5.json 19/10   # negative control: expected rc=1, "NOT ALL VERIFIED"
run c7_sample    sample_rules.py 7 40000 1
run enum7        enum_rules.py 7 logs/rules7.json
run bern7        bern_check.py 7 logs/rules7.json
run bern7_neg    bern_check.py 7 logs/rules7.json 29/10   # negative control: expected rc=1
