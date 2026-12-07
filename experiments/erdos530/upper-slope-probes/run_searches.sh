#!/bin/sh
# Optional: regenerate kernels/*.json and search-*.log (float searches, deterministic; fixed seeds).
# Runs the seven searches in parallel on one core each; about 10 min wall time on 4 vCPUs.
# verify_kernels.py checks the saved kernels without rerunning this.
cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
run() { python3 -B search.py "$@" > "search-R$1-t$2-x$3-s$4.log" 2>&1; }
run 12.5 0 4 0 4 32 kernels/R12.5-t0.json &
run 12.25 0 4 0 4 32 kernels/R12.25-t0.json &
run 12 0 0 1 4 32 kernels/R12-t0.json &
run 12 0 4 0 4 32 kernels/R12-t0-x4.json &
run 12 1 0 0 3 32 kernels/R12-t1.json &
run 11 2 0 0 3 32 kernels/R11-t2.json &
run 10 3 0 0 3 32 kernels/R10-t3.json &
wait
