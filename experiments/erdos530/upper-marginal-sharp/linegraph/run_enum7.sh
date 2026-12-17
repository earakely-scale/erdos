#!/usr/bin/env bash
# ENUM7.md (t-9215289d12): every generic maximum-weight matching rule on L(H) for the 7-vertex, 8-edge odd sets H of
# lg_check.py (C7 plus a chord of either type, theta(2,3,3)), and the full odd-set facet x(E(H)) <= 3 on [0,1]^8.
# Runs ../antihole/bern_fast.py unchanged, and ../antihole/enum_fast.py unchanged through enum7_fast.py (one
# presolve-off fallback where enum_fast would stop; ENUM7.md θ section), on the facet spec printed by enum7_specs.py.
# Each logs/<name>.log ends with its command line, exit code and wall time. Needs python3 with numpy and scipy.
#   ./run_enum7.sh control                    C7 through the g6 path: same list as ../antihole/logs/rules_fast_C7.json,
#                                             and cycle_sample_std.py reproduces ../antihole/logs/std_C7.log
#   ./run_enum7.sh specs                      logs/enum7_specs.log
#   ./run_enum7.sh enum  TAG [workers]        enum7_fast.py, resumable (job files in $JOBS7/enum7_TAG, default
#                                             ../antihole/jobs/enum7_TAG, git-ignored); rules in $RULES7/rules7_TAG.json
#   ./run_enum7.sh jobs  TAG [secs] [workers] partial rerun: enum7_fast.py in a fresh scratch dir for secs (default 300),
#                                             then every job file it wrote must match logs/jobs7_TAG.tsv (jobs7_manifest.py)
#   ./run_enum7.sh merge TAG [workers]        ../join/merge_par.py: enum_fast's final phase, if a timeout stopped it
#   ./run_enum7.sh bern  TAG [chunks] [par]   bern_fast.py --crosscheck on rules[i::chunks], par at a time; resumable
#                                             only through stamps in $RULES7/bern7_TAG_K<chunks>/ (sha256 of each chunk)
#   ./run_enum7.sh neg   TAG [step]           negative control: rhs 2 on rules[::step]; must exit 1 with a corner violation
# TAG is one of H7_C7_1_m8_1, H7_C7_1_m8_2, H7_theta_m8_1. The rule lists (35–66 MB) are not committed;
# RULES7 defaults to ../antihole/jobs/enum7_rules (git-ignored).
set -u -o pipefail   # a pipeline into tee fails if the command before tee fails
cd "$(dirname "$0")"; mkdir -p logs
JOBS7=${JOBS7:-../antihole/jobs}; RULES7=${RULES7:-../antihole/jobs/enum7_rules}; mkdir -p "$RULES7"
run() { local name=$1; shift; local t0=$(date +%s); python3 -B "$@" > logs/$name.log 2>&1; local rc=$?; echo "[$name] rc=$rc $(( $(date +%s) - t0 ))s: python3 -B $*" | tee -a logs/$name.log; return $rc; }
hname() { case $1 in H7_C7_1_m8_1) echo 'H7:C7+1:m8#1';; H7_C7_1_m8_2) echo 'H7:C7+1:m8#2';; H7_theta_m8_1) echo 'H7:theta(2,3,3):m8#1';; *) echo "unknown TAG $1" >&2; exit 2;; esac; }
spec() { python3 -B enum7_specs.py --spec "$(hname "$1")"; }
chunk() { python3 -B -c "import json,sys; r=json.load(open(sys.argv[1])); json.dump(r[int(sys.argv[2])::int(sys.argv[3])], open(sys.argv[4],'w'))" "$@"; }
case ${1:-} in enum|jobs|merge|bern|neg)   # every TAG stage needs the facet spec; stop if enum7_specs.py gives none
  [ -n "${2:-}" ] || { sed -n 2,19p "$0"; exit 2; }
  S=$(spec "$2") && [ -n "$S" ] || { echo "FAILED: enum7_specs.py printed no facet spec for TAG ${2}"; exit 1; } ;;
esac
case ${1:-} in
control)
  run enum7_C7_control ../antihole/enum_fast.py 'g6:FhCKG:1,1,1,1,1,1,1:3' logs/rules_C7_g6.json --workers 2 --jobs "$JOBS7/enum7_C7_g6" || exit 1
  python3 -B -c "import json,sys; a=json.load(open(sys.argv[1])); b=json.load(open(sys.argv[2])); ok=sorted(map(tuple,a))==sorted(map(tuple,b)); print('identical' if ok else 'DIFFERENT', len(a), len(b)); sys.exit(0 if ok else 1)" logs/rules_C7_g6.json ../antihole/logs/rules_fast_C7.json | tee -a logs/enum7_C7_control.log || exit 1
  t0=$(date +%s); python3 -B -I -S ../antihole/cycle_sample_std.py logs/rules_C7_g6.json 100000 --n 7 > logs/std7_C7_control.log 2>&1; rc=$?
  echo "[std7_C7_control] rc=$rc $(( $(date +%s) - t0 ))s: python3 -B -I -S ../antihole/cycle_sample_std.py logs/rules_C7_g6.json 100000 --n 7" >> logs/std7_C7_control.log
  [ $rc = 0 ] || { echo "FAILED: cycle_sample_std.py exited $rc"; exit 1; }
  diff <(head -n -1 ../antihole/logs/std_C7.log) <(head -n -1 logs/std7_C7_control.log) || { echo "FAILED: std7_C7_control.log differs from std_C7.log"; exit 1; }
  echo "std_C7.log reproduced line for line" ;;
specs) run enum7_specs enum7_specs.py ;;
enum)   # each (resumed) piece is appended to logs/enum7_TAG.log after a '$ piece' header line
  T=$2; a=("$S" "$RULES7/rules7_$T.json" --workers ${3:-3} --jobs "$JOBS7/enum7_$T"); t0=$(date +%s)
  echo "\$ piece started $(date -u +%FT%TZ) (enum7_fast.py: enum_fast.py + presolve-off fallback)" >> logs/enum7_$T.log
  python3 -B enum7_fast.py "${a[@]}" >> logs/enum7_$T.log 2>&1; rc=$?
  echo "[enum7_$T] rc=$rc $(( $(date +%s) - t0 ))s: python3 -B enum7_fast.py ${a[*]}" | tee -a logs/enum7_$T.log; exit $rc ;;
jobs)   # writes nothing under logs/; the scratch dir is kept and printed
  T=$2; tmp=$(mktemp -d)
  timeout ${3:-300} python3 -B enum7_fast.py "$S" "$tmp/rules.json" --workers ${4:-2} --jobs "$tmp/jobs" > "$tmp/enum.log" 2>&1
  echo "scratch $tmp (enum rc=$? after at most ${3:-300} s)"
  python3 -B jobs7_manifest.py check "$tmp/jobs" logs/jobs7_$T.tsv > "$tmp/check.log"; rc=$?
  grep -v ' MATCH$' "$tmp/check.log"; exit $rc ;;
merge)   # enum_fast's final phase in parallel (../join/merge_par.py), when a timeout stopped it after the last job
  T=$2; run merge7_$T ../join/merge_par.py "$S" "$RULES7/rules7_$T.json" --jobs "$JOBS7/enum7_$T" --workers ${3:-4} ;;
bern)   # never trusts logs/: a chunk is skipped only if a stamp from an earlier bern run on the same RULES7 records
        # the same sha256 for rules[i::K], so a fresh RULES7 (or a changed rule list) reruns bern_fast.py on every chunk
  T=$2; K=${3:-8}; P=${4:-4}; tmp=$(mktemp -d); st="$RULES7/bern7_${T}_K$K"; mkdir -p "$st"
  python3 -B -c "import hashlib,json,sys; r=json.load(open(sys.argv[1])); K=int(sys.argv[2])
for i in range(K):
    b=json.dumps(r[i::K]).encode(); open(f'{sys.argv[3]}/c{i}.json','wb').write(b); print(hashlib.sha256(b).hexdigest(), len(r[i::K]))" \
    "$RULES7/rules7_$T.json" $K "$tmp" > "$tmp/sha" || { echo "FAILED: cannot split $RULES7/rules7_$T.json"; exit 1; }
  for i in $(seq 0 $((K - 1))); do
    h=$(sed -n "$((i + 1))p" "$tmp/sha")   # "<sha256> <rows>" of $tmp/c$i.json = rules[i::K]
    [ -f "$st/$i" ] && [ "$(cat "$st/$i")" = "$h $S" ] && continue   # resumable: same input, stride and spec
    rm -f "$st/$i"
    { run bern7_${T}_$i ../antihole/bern_fast.py "$S" "$tmp/c$i.json" --crosscheck; rc=$?
      echo "(chunk $i of $K: rules[$i::$K] of rules7_$T.json, sha256 ${h% *})" >> logs/bern7_${T}_$i.log
      n=$(sed -n 's/.* rules \([0-9]*\)$/\1/p' logs/bern7_${T}_$i.log | head -1)
      [ $rc = 0 ] && grep -q "^ALL VERIFIED" logs/bern7_${T}_$i.log && [ "$n" = "${h#* }" ] && echo "$h $S" > "$st/$i"; } &
    while [ "$(jobs -rp | wc -l)" -ge "$P" ]; do sleep 5; done
  done; wait
  bad=0; tot=0
  for i in $(seq 0 $((K - 1))); do
    h=$(sed -n "$((i + 1))p" "$tmp/sha")
    if [ -f "$st/$i" ] && [ "$(cat "$st/$i")" = "$h $S" ]; then tot=$((tot + ${h#* })); else echo "not verified: chunk $i"; bad=1; fi
  done; rm -rf "$tmp"
  [ $bad = 0 ] || { echo "FAILED: some chunk is not ALL VERIFIED"; exit 1; }
  all=$(python3 -B -c "import json,sys; print(len(json.load(open(sys.argv[1]))))" "$RULES7/rules7_$T.json")
  [ "$tot" = "$all" ] || { echo "FAILED: chunk class counts add up to $tot, the list has $all"; exit 1; }
  echo "all $K chunks of $T ALL VERIFIED, $tot classes = the whole list" ;;
neg)
  T=$2; st=${3:-100}; tmp=$(mktemp -d); chunk "$RULES7/rules7_$T.json" 0 $st "$tmp/neg.json"
  run bern7_${T}_neg ../antihole/bern_fast.py "${S%:3}:2" "$tmp/neg.json"; rc=$?; rm -rf "$tmp"
  if [ $rc -ne 1 ] || ! grep -q "corner violation" logs/bern7_${T}_neg.log; then echo "FAILED: negative control (rc=$rc)"; exit 1; fi
  echo "[bern7_${T}_neg] negative control failed as expected" | tee -a logs/bern7_${T}_neg.log ;;
*) sed -n 2,19p "$0"; exit 2 ;;
esac
