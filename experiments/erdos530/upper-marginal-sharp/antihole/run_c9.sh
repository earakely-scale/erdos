#!/usr/bin/env bash
# Reruns the C9 checks of NOTES.md §7 (t-999d5a5e8d): the rank facet x(V) <= 4 of STAB(C9) for every generic
# maximum-a-weight rule, with the accepted pipeline of §2 (enum_fast.py + bern_fast.py) and an independent sampler.
# Each logs/<name>.log ends with its command line, exit code and wall time. Needs python3 with numpy and scipy.
# Times at load 12-37 on a 4-core host with 3 workers (NOTES.md §7): about 57 min in all, of which enum_C9 is ~37 min
# (its final single-threaded merge alone ~32 min) and bfast_C9 + bfast_C9_neg ~18 min; the other stages take ~3 min.
# Resumable: an interrupted enum_fast run keeps its finished jobs in the jobs directory (default jobs/C9, git-ignored)
# and a rerun skips them (the merge is not resumable); use a fresh directory for a clean rerun. To split a rerun over
# two sessions: './run_c9.sh 3 DIR' until enum_C9 has passed, then './run_c9.sh 3 DIR bfast_C9'. enum_C9 rewrites
# logs/rules_C9.json, so 'git diff --quiet logs/rules_C9.json' (or its sha256 in NOTES.md §7) checks it is byte-identical.
# A failed stage stops the run with exit status 1. The negative controls count only with rc=1 and the expected message
# ("corner violation" for bern_fast at 39/10, "MISSING" for the sampler with a class dropped).
# 'ALL STAGES PASSED' and exit 0 mean every stage passed.
# A third argument resumes at that stage (e.g. bfast_C9_neg): earlier stages are skipped and keep their logs.
# Usage: ./run_c9.sh [workers] [jobs dir] [first stage]
set -u
cd "$(dirname "$0")"; mkdir -p logs
W=${1:-3}
JOBS=${2:-jobs/C9}
FROM=${3:-}
skip() { if [ -n "$FROM" ] && [ "$1" != "$FROM" ]; then echo "[$1] skipped (resuming at $FROM; logs/$1.log is from an earlier run)"; return 0; fi; FROM=; return 1; }
run() { local name=$1; shift; local t0=$(date +%s); timeout 7200 python3 -B "$@" > logs/$name.log 2>&1; local rc=$?; echo "[$name] rc=$rc $(( $(date +%s) - t0 ))s: python3 -B $*" | tee -a logs/$name.log; return $rc; }
pos() { skip "$1" && return 0; run "$@" || { echo "FAILED: $1 (see logs/$1.log)"; exit 1; }; }
neg() { local msg=$1; shift; skip "$1" && return 0; run "$@"; local rc=$?; if [ $rc -ne 1 ] || ! grep -q "$msg" logs/$1.log; then echo "FAILED: negative control $1 (rc=$rc; expected rc=1 with '$msg')"; exit 1; fi; echo "[$1] negative control failed as expected"; }
pos stab_C9  stab_check.py C9                                               # facets: x >= 0, the 9 edges, x(V) <= 4
pos enum_C9  enum_fast.py C9 logs/rules_C9.json --workers $W --jobs "$JOBS"  # all generic max-a rules, up to D9
pos bfast_C9 bern_fast.py C9 logs/rules_C9.json --crosscheck                # 4 - sum rho_v gamma_v^2 >= 0 on [0,1]^9
neg "corner violation" bfast_C9_neg bern_fast.py C9 logs/rules_C9.json 39/10   # negative control: expected rc=1
pos sample_C9 c9_sample_check.py logs/rules_C9.json 600000                  # independent sampler, seed 2
neg "MISSING" sample_C9_neg c9_sample_check.py logs/rules_C9.json 60000 --negative   # one class dropped: expected rc=1
[ -z "$FROM" ] || { echo "FAILED: no stage named $FROM"; exit 1; }
echo "ALL STAGES PASSED"
exit 0
