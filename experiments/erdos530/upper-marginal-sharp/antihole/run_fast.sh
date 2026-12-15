#!/usr/bin/env bash
# Reruns the checks of NOTES.md §2 (t-35a3498a34): the fast enumerator against the old W6 and C7 lists, then C̄₇.
# Each logs/<name>.log ends with its command line, exit code and wall time. Needs python3 with numpy and scipy.
# Times at load ~18 on a 4-core host with 3 workers: W6 and C7 under a minute each, A7 about 25 minutes (10 in the
# parallel jobs, the rest in the single-threaded exact re-check), each bern_fast run about 2 minutes.
# './run_fast.sh 3 full' also runs the original bern_check_g.py on A7 (about 30 more minutes; same verdict). Resumable: an interrupted enum_fast run keeps its finished
# jobs in jobs/<name>/ (git-ignored) and a rerun skips them; delete jobs/ for a clean rerun.
# A failed stage (or a list that differs) stops the run with exit status 1; the negative control counts only with
# rc=1 and a reported corner violation. 'ALL STAGES PASSED' and exit 0 mean every stage passed.
# Usage: ./run_fast.sh [workers] [full]
set -u
cd "$(dirname "$0")"; mkdir -p logs
W=${1:-3}
run() { local name=$1; shift; local t0=$(date +%s); timeout 7200 python3 -B "$@" > logs/$name.log 2>&1; local rc=$?; echo "[$name] rc=$rc $(( $(date +%s) - t0 ))s: python3 -B $*" | tee -a logs/$name.log; return $rc; }
pos() { run "$@" || { echo "FAILED: $1 (see logs/$1.log)"; exit 1; }; }
neg() { run "$@"; local rc=$?; if [ $rc -ne 1 ] || ! grep -q "corner violation" logs/$1.log; then echo "FAILED: negative control $1 (rc=$rc; expected rc=1 with a corner violation)"; exit 1; fi; echo "[$1] negative control failed as expected"; }
same() { python3 -B -c "import json,sys; a=json.load(open(sys.argv[1])); b=json.load(open(sys.argv[2])); print('identical' if sorted(map(tuple,a))==sorted(map(tuple,b)) else 'DIFFERENT', len(a), len(b), sys.argv[1], sys.argv[2]); sys.exit(0 if sorted(map(tuple,a))==sorted(map(tuple,b)) else 1)" "$1" "$2" | tee -a "$3"; [ "${PIPESTATUS[0]}" -eq 0 ] || { echo "FAILED: $1 differs from $2"; exit 1; }; }
# 1. the new enumerator reproduces the old lists exactly
pos efast_W6 enum_fast.py W6 logs/rules_fast_W6.json --workers $W
same logs/rules_fast_W6.json logs/rules_W6.json logs/efast_W6.log           # enum_rules_g.py's list (t-656776cb65)
pos efast_C7 enum_fast.py C7 logs/rules_fast_C7.json --workers $W
same logs/rules_fast_C7.json ../cmax/logs/rules7.json logs/efast_C7.log     # ../cmax/enum_rules.py's list (t-788385d4bd)
pos bfast_W6 bern_fast.py W6 logs/rules_W6.json --crosscheck                # same verdicts and boxes as logs/bern_W6.log
# 2. C̄₇
pos stab_A7  stab_check.py A7
pos enum_A7  enum_fast.py A7 logs/rules_A7.json --workers $W
pos bfast_A7 bern_fast.py A7 logs/rules_A7.json --crosscheck                # the fast checker, same verdict
neg bfast_A7_neg bern_fast.py A7 logs/rules_A7.json 19/10                   # negative control: expected rc=1
# 3. sampling estimates for the C̄₉ cost of NOTES.md §6 [numerical]
pos sample_A7 sample_count.py A7 60000
pos sample_A9 sample_count.py A9 60000
[ "${2:-}" = full ] && pos bern_A7 bern_check_g.py A7 logs/rules_A7.json   # the original checker, K = 2
echo "ALL STAGES PASSED"
exit 0
