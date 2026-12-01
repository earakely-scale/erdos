# Erdős #30, track B: the Delsarte-type LP for Sidon sets in [1, N]

Task t-24018986c4. This is numerical data, not a proof. All asymptotic statements are extrapolations from N ≤ 2800. Nothing in the Lean library depends on it.

## The relaxation

For a Sidon set A ⊆ [1, N] with |A| = k, let R(d) = #{(a, b) ∈ A² : a − b = d}. Then:

- R(0) = k, and R(−d) = R(d) ∈ [0, 1] for d ≠ 0;
- R(d) = 0 for |d| ≥ N;
- k + 2·Σ_{d≥1} R(d) = k²;
- P(θ) = k + 2·Σ_{d≥1} R(d) cos(2πdθ) ≥ 0 for all θ.

k_LP(N) is the largest integer k for which this LP is feasible.

## Method (`delsarte_lp.py`, `ipm.py`)

- **Reduction.** For fixed k, let M(k) = max Σ_{d≥1} R(d) subject to the box and positivity constraints. The feasible set is convex and contains R = 0, so the LP with the equality constraint is feasible iff M(k) ≥ k(k−1)/2. The function g(k) = M(k) − k(k−1)/2 is concave, so the real root k* comes from a Newton iteration started to the right of the root. The derivative dM/dk is the sum of the row duals. k_LP = ⌊k*⌋.
- **Positivity grid.** Positivity starts on the grid θ_j = j/(8N), j = 0..4N. That is 4N+1 points in [0, 1/2], or 8N points on the circle.
- **Grid check and cuts.** P is then evaluated on a 32N-point grid in [0, 1/2] (64N on the circle) by FFT. Every local minimum of P below 0.01·k is polished on the continuous θ by golden-section search. Any minimum with P < −10⁻⁶·k is added as a new row (a cutting plane), and the LP is solved again.
- **Final check.** The reported `min_P/k` is the minimum of P/k over a 64N-point grid in [0, 1/2]. The 20 smallest local minima are again polished on the continuum. Every row reports |min_P/k| < 10⁻⁶.
- **Numerical lower estimate (`k_est_low`, formerly `k_certified_low`).** If the polished min_P/k were the true continuum minimum, scaling R by 1/(1 + |min_P/k|) would make P ≥ 0 everywhere and show feasibility for every k up to `k_est_low`. This is not a certificate: polishing selected grid minima gives no rigorous bound on P between grid points. The column agrees with k* to about 5·10⁻⁵.
- **`--finecheck`.** Also evaluates min_P/k on a 4× finer (512N) grid with polishing, and saves R to `R_<N>.npy` (first entry k*).
- **Solver.** The LP is solved with a dense Mehrotra interior-point method (`ipm.py`). Its normal matrix is Toeplitz-plus-Hankel, so it is assembled in O(n·m), followed by one n×n Cholesky per iteration.
  - scipy's `linprog(method="highs-ipm")` gives the same values (I checked N ≤ 300 in turn 1) but is far slower: N = 250 took 150 s, and N = 1000 would take hours.
  - Switch to HiGHS with `solver="highs"` in `LP(...)`.
- **The `--nogrid` flag.** It skips the extra solve of the pure 4N-grid LP. With the full mode, the `k_grid4N` column shows that the pure grid gives a slightly larger value (an upper bound): 27.225 versus 27.024 at N = 500.

## How to rerun

    python3 delsarte_lp.py                                                     # N=100,200,300,500,1000, about 7 min
    python3 delsarte_lp.py --Ns 100,200,300,500,700,1000 --nogrid --c0 0.99   # run_sweep_1000.log (10.3 min)
    python3 delsarte_lp.py --Ns 1400 --nogrid --c0 0.984                       # run_1400.log (11 min)
    python3 delsarte_lp.py --Ns 300,500                                        # with the k_grid4N column
    python3 delsarte_lp.py --Ns 2000 --nogrid --c0 0.98 --finecheck            # run_2000.log (5 min with OpenBLAS)
    python3 delsarte_lp.py --Ns 2800 --nogrid --c0 0.978 --finecheck           # run_2800.log (18 min)

## Results

See `run_sweep_1000.log` and `RESULTS.md`, which has the table, the fit and its interpretation.
