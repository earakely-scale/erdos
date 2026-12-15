#!/usr/bin/env bash
# Reruns the C11 checks of NOTES.md §8 (t-f349ff0cff): the rank facet x(V) <= 5 of STAB(C11) for every generic
# maximum-a-weight rule, with enum_conn.py (branching at connected X only, Lemma CC), bern_fast.py and an independent
# sampler. Each logs/<name>.log ends with its command line, exit code and wall time. Needs python3 with numpy and scipy.
# Times at load 10-14 on a shared 4-core host with 3-4 workers are in NOTES.md §8.
# Stages:
#   conn_C9       enum_conn.py on C9 must reproduce logs/rules_C9.json byte for byte (sha256 in §7), ~5 min.
#   enum_C11      enum_conn.py C11: resumable jobs (default jobs/C11conn, git-ignored; a rerun skips finished jobs and
#                 asserts the frontier is unchanged), then the parallel merge. Writes logs/rules_C11.json.gz (gzip -n,
#                 so the bytes depend only on the list) and prints the sha256 of the uncompressed list.
#   bern          bfast_C11_<i>, i = 0..31: bern_fast.py C11 on chunk i of 32 (classes i, i+32, ...; ~790 classes,
#                 0.04-0.09 s of CPU per class, 210-460 s of wall time per chunk at load 12-19), at most P (default
#                 6) at once; each must print ALL VERIFIED. Resumable: after a chunk passes, the jobs directory gets
#                 bern/stamp_<i> with the sha256 of chunk_<i>.json and of the checker (bern_fast.py, graphs.py). A
#                 chunk is kept, not rerun, only if its stamp matches the current chunk and checker and its log has
#                 rc=0 and ALL VERIFIED. So a fresh jobs directory (no stamps) reruns every chunk; the tracked logs
#                 alone never pass the stage.
#   group checks (run in parallel): bfast_C11_cross_<j>, bern_fast.py --crosscheck on single classes spread over the
#                 list (the tensor-product cross-check costs ~95 s per class on C11, so it is run on 6 classes, not on
#                 every 50th); bfast_C11_neg, the negative control on every 40th class with 49/10 in place of 5
#                 (expected rc=1 with "corner violation"); indep_C11, cycle_sample_check.py --n 11 (shares no code
#                 with the enumerator), 200 000 kept samples; indep_C11_neg, the same with the first sampled class
#                 dropped (expected rc=1 with "MISSING"); std_C11 and std_C11_neg, the same two checks by
#                 cycle_sample_std.py under python3 -I -S (standard library only, arc dynamic program, seed 7);
#                 std_C9 and std_C9_neg, cycle_sample_std.py on logs/rules_C9.json (C9 control);
#                 bfast_C9_fast, bern_fast.py on all 1 903 C9 classes, whose
#                 lines must equal logs/bfast_C9.log's apart from the cross-check wording (regression for the speed-up).
# A failed stage stops the run with exit status 1. 'ALL STAGES PASSED' and exit 0 mean every stage passed.
# A third argument resumes at that stage or group (conn_C9, enum_C11, bern, checks): earlier ones keep their logs.
# Usage: [P=chunks at once] ./run_c11.sh [workers, default 3] [jobs dir, default jobs] [first stage or group]
set -u
cd "$(dirname "$0")"; mkdir -p logs
W=${1:-3}
JOBS=${2:-jobs}
FROM=${3:-}
K=32                                    # Bernstein chunks (~0.9 GB of memory each while running)
P=${P:-6}                               # Bernstein chunks run at once
mkdir -p "$JOBS/bern"
skip() { if [ -n "$FROM" ] && [ "$1" != "$FROM" ]; then echo "[$1] skipped (resuming at $FROM; logs/$1.log is from an earlier run)"; return 0; fi; FROM=; return 1; }
run() { local name=$1; shift; local t0=$(date +%s); timeout 36000 python3 -B "$@" > logs/$name.log 2>&1; local rc=$?; echo "[$name] rc=$rc $(( $(date +%s) - t0 ))s: python3 -B $*" | tee -a logs/$name.log; return $rc; }
pos() { skip "$1" && return 0; run "$@" || { echo "FAILED: $1 (see logs/$1.log)"; exit 1; }; }
neg() { local msg=$1; shift; skip "$1" && return 0; run "$@"; local rc=$?; if [ $rc -ne 1 ] || ! grep -q "$msg" logs/$1.log; then echo "FAILED: negative control $1 (rc=$rc; expected rc=1 with '$msg')"; exit 1; fi; echo "[$1] negative control failed as expected"; }
sha() { python3 -I -c "import gzip,hashlib,sys; p=sys.argv[1]; d=(gzip.open if p.endswith('.gz') else open)(p,'rb').read(); print(hashlib.sha256(d).hexdigest(), len(d), 'bytes', p)" "$1"; }

if ! skip conn_C9; then
  pos conn_C9 enum_conn.py C9 "$JOBS/conn_C9.json" --workers $W --jobs "$JOBS/C9conn"
  if cmp -s "$JOBS/conn_C9.json" logs/rules_C9.json; then echo "[conn_C9] output is byte-identical to logs/rules_C9.json: $(sha logs/rules_C9.json)" | tee -a logs/conn_C9.log
  else echo "FAILED: conn_C9 output differs from logs/rules_C9.json"; exit 1; fi
fi
if ! skip enum_C11; then
  pos enum_C11 enum_conn.py C11 "$JOBS/rules_C11.json" --workers $W --jobs "$JOBS/C11conn"
  gzip -n -9 -c "$JOBS/rules_C11.json" > logs/rules_C11.json.gz
  echo "[enum_C11] wrote logs/rules_C11.json.gz; uncompressed: $(sha logs/rules_C11.json.gz)" | tee -a logs/enum_C11.log
fi
# chunk files for the Bernstein stages (always rebuilt from logs/rules_C11.json.gz; cheap)
python3 -I -c "
import gzip, json, sys
r = json.load(gzip.open(sys.argv[1])); K = int(sys.argv[2]); d = sys.argv[3]
for i in range(K): json.dump(r[i::K], open(d + '/chunk_%d.json' % i, 'w'))
json.dump(r[::40], open(d + '/neg.json', 'w'))
for j in range(6): json.dump([r[j * (len(r) - 1) // 5]], open(d + '/cross_%d.json' % j, 'w'))
print('classes', len(r), 'chunks', K, 'negative-control classes', len(r[::40]), 'cross-check classes', [j * (len(r) - 1) // 5 for j in range(6)])
" logs/rules_C11.json.gz $K "$JOBS/bern" || { echo "FAILED: chunking logs/rules_C11.json.gz"; exit 1; }
# a group of stages run in parallel: each argument is "name|expect|python args" with expect = pos or the negative
# control's message; the group fails if any stage fails (or a negative control does not fail as expected)
group() { local gname=$1; shift; if skip "$gname"; then return 0; fi
  local specs=("$@") pids=() fail=0
  for sp in "${specs[@]}"; do IFS='|' read -r nm ex cmd <<< "$sp"; run $nm $cmd & pids+=($!); done
  for t in "${!specs[@]}"; do IFS='|' read -r nm ex cmd <<< "${specs[$t]}"; wait ${pids[$t]}; local rc=$?
    if [ "$ex" = pos ]; then [ $rc -eq 0 ] || { echo "FAILED: $nm (see logs/$nm.log)"; fail=1; }
    elif [ $rc -ne 1 ] || ! grep -q "$ex" logs/$nm.log; then echo "FAILED: negative control $nm (rc=$rc; expected rc=1 with '$ex')"; fail=1
    else echo "[$nm] negative control failed as expected"; fi; done
  [ $fail -eq 0 ] || exit 1; }
B="$JOBS/bern"
# the Bernstein chunks: at most P at once. A chunk that passes gets $B/stamp_<i> = the sha256 of its chunk file and
# of the checker. A chunk is kept only if its stamp equals the current one and its log has rc=0 and ALL VERIFIED;
# the stage passes only if every chunk is kept or passes in this run.
dig() { python3 -I -c "import hashlib,sys; print(' '.join(hashlib.sha256(open(p,'rb').read()).hexdigest() for p in sys.argv[1:]))" "$@"; }
stamp_of() { echo "chunk $(dig $B/chunk_$1.json) checker $(dig bern_fast.py graphs.py) ALL VERIFIED"; }
log_ok() { grep -q '^ALL VERIFIED$' logs/bfast_C11_$1.log 2>/dev/null && grep -q "^\[bfast_C11_$1\] rc=0 " logs/bfast_C11_$1.log; }
done_chunk() { [ -f $B/stamp_$1 ] && [ "$(cat $B/stamp_$1)" = "$(stamp_of $1)" ] && log_ok $1; }
bern_chunk() { rm -f $B/stamp_$1; run bfast_C11_$1 bern_fast.py C11 $B/chunk_$1.json && log_ok $1 && stamp_of $1 > $B/stamp_$1; }
if ! skip bern; then
  for ((i = 0; i < K; i++)); do
    if done_chunk $i; then echo "[bfast_C11_$i] stamp matches (same chunk and checker), kept: $(tail -n 1 logs/bfast_C11_$i.log)"; continue; fi
    while [ "$(jobs -rp | wc -l)" -ge "$P" ]; do wait -n; done
    bern_chunk $i &
  done
  wait
  for ((i = 0; i < K; i++)); do done_chunk $i || { echo "FAILED: bfast_C11_$i (see logs/bfast_C11_$i.log)"; exit 1; }; done
  echo "[bern] all $K chunks ALL VERIFIED"
fi
group checks "bfast_C11_cross_0|pos|bern_fast.py C11 $B/cross_0.json --crosscheck" \
  "bfast_C11_cross_1|pos|bern_fast.py C11 $B/cross_1.json --crosscheck" "bfast_C11_cross_2|pos|bern_fast.py C11 $B/cross_2.json --crosscheck" \
  "bfast_C11_cross_3|pos|bern_fast.py C11 $B/cross_3.json --crosscheck" "bfast_C11_cross_4|pos|bern_fast.py C11 $B/cross_4.json --crosscheck" \
  "bfast_C11_cross_5|pos|bern_fast.py C11 $B/cross_5.json --crosscheck" \
  "bfast_C11_neg|corner violation|bern_fast.py C11 $B/neg.json 49/10" \
  "indep_C11|pos|cycle_sample_check.py logs/rules_C11.json.gz 200000 --n 11" \
  "indep_C11_neg|MISSING|cycle_sample_check.py logs/rules_C11.json.gz 20000 --n 11 --negative" \
  "std_C11|pos|-I -S cycle_sample_std.py logs/rules_C11.json.gz 200000 --n 11" \
  "std_C11_neg|MISSING|-I -S cycle_sample_std.py logs/rules_C11.json.gz 20000 --n 11 --negative" \
  "std_C9|pos|-I -S cycle_sample_std.py logs/rules_C9.json 100000 --n 9" \
  "std_C9_neg|MISSING|-I -S cycle_sample_std.py logs/rules_C9.json 20000 --n 9 --negative" \
  "bfast_C9_fast|pos|bern_fast.py C9 logs/rules_C9.json"
if [ -f logs/bfast_C9_fast.log ]; then
  diff <(grep -v '^self-tests\|^\[' logs/bfast_C9.log) <(grep -v '^self-tests\|^\[' logs/bfast_C9_fast.log) > /dev/null \
    || { echo "FAILED: logs/bfast_C9_fast.log does not repeat the lines of logs/bfast_C9.log"; exit 1; }
  echo "[bfast_C9_fast] same lines as logs/bfast_C9.log, apart from the cross-check wording and the rc line"
fi
[ -z "$FROM" ] || { echo "FAILED: no stage named $FROM"; exit 1; }
echo "ALL STAGES PASSED"
exit 0
