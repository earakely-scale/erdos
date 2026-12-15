#!/usr/bin/env bash
# Reruns every stage of conf_bipartite.md and writes logs/conf_bipartite.log (standard library python3; the
# crosscheck stage also imports the accepted conf_repair.py / maxrule_lp.py, which need numpy and scipy).
# Each stage logs its command line, rc and wall time; a failed stage makes the script exit 1.
set -u
cd "$(dirname "$0")"; mkdir -p logs
LOG=logs/conf_bipartite.log; : > $LOG; fail=0
stage() { local t0=$(date +%s); echo "== python3 -B conf_bipartite.py $*" >> $LOG
  python3 -B conf_bipartite.py "$@" >> $LOG 2>&1; local rc=$?
  echo "[rc=$rc $(( $(date +%s) - t0 ))s] conf_bipartite.py $*" | tee -a $LOG; [ $rc -eq 0 ] || fail=1; }
stage crosscheck --maxn 8 --brute-max 6 --q 1/2 1/5 3/10
stage point 2 1 1/5 b --brute
stage point 5 4 1/5 b --brute
stage point 1 6 1/5 a --brute
stage table 1/2 16 1 --exact
stage table 1/5 40 1
stage table 1/10 80 2
stage table 1/20 160 4
stage table 1/50 400 10
stage table 1/100 800 20
for qb in 1/2:16 1/5:40 1/10:80 1/20:160 1/50:400 1/100:800; do stage star ${qb%%:*} ${qb##*:}; done   # b <= 8/q
stage poisson 0 8 0.25 0 8 0.25
stage poisson 0 0.5 0.01 1 2 0.01 --quiet
stage poisson 0 0.02 0.001 1.3 1.45 0.001 --quiet
stage starlimit
if [ $fail -eq 0 ]; then echo "ALL STAGES PASSED" | tee -a $LOG; else echo "SOME STAGE FAILED" | tee -a $LOG; exit 1; fi
