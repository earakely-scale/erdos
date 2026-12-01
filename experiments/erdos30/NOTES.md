# NOTES for task t-24018986c4 (Delsarte LP for Sidon sets)
Turn 2 (2026-12-01 06:49-07:49 UTC):
- Custom dense IPM (ipm.py) plus Newton on k. Sweep N=100..1000: run_sweep_1000.log (620 s total).
- c(N) peaks at about 0.9875 near N=300, then falls to 0.9833 at N=1000. Fits are in RESULTS.md.
- N=1400: c=0.98153 (run_1400.log, 672 s). The 3-term fit predicted it. Results and fits are in RESULTS.md; the task is submitted.
- N=2000 is not feasible in one turn with the reference BLAS (one Cholesky takes about 5 s).
Turn 3 (08:0x UTC, after send-back): with OpenBLAS, N=2000 (run_2000.log, 312 s, c=0.97955) and N=2800 (run_2800.log, 1061 s, c=0.97761) with --finecheck (512N grid).
Renamed k_certified_low to k_est_low (numerical estimate). Refit in RESULTS.md: c_inf ≈ 0.94 ± 0.01 (extrapolation). Resubmitted.
