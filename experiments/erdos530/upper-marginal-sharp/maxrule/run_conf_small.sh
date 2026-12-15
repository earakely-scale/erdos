#!/usr/bin/env bash
# Reruns conf_small.md (t-7cf08db10c) and writes logs/conf_small.log: all stages of conf_small.py
# (standard library python3; the crosscheck stage also imports the accepted conf_repair.py / maxrule_lp.py,
# which need numpy and scipy). Logs the command line, rc and wall time; exits 1 if the run fails.
set -u
cd "$(dirname "$0")"; mkdir -p logs
LOG=logs/conf_small.log; : > $LOG
t0=$(date +%s); echo "== python3 -B conf_small.py --q 1/2 1/5 1/10" >> $LOG
python3 -B conf_small.py --q 1/2 1/5 1/10 >> $LOG 2>&1; rc=$?
echo "[rc=$rc $(( $(date +%s) - t0 ))s] conf_small.py --q 1/2 1/5 1/10" | tee -a $LOG
exit $rc
