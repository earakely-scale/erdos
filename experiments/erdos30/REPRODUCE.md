# Independent reproduction of k*(N) for N = 50, 100, 150 (`indep_lp.py`)

This is a **numerical reproduction, not a certificate**. It recomputes the first three rows of `RESULTS.md` (lines 7–9) with a second code path and a different LP algorithm (HiGHS simplex instead of interior point). The library differs only for N = 100 (see below). It does not prove that any of these values is the exact LP optimum, and it does not certify feasibility between grid points.

## What is independent

- `indep_lp.py` was written from `README.md`, section "The relaxation". It does **not** import `delsarte_lp.py` or `ipm.py` (it imports only `argparse`, `math`, `sys`, `time`, `numpy`, `scipy`).
- The solver is `scipy.optimize.linprog(method="highs")` (HiGHS, run as a simplex here). The three `RESULTS.md` rows came from two interior-point code paths: N = 100 from the author's own `ipm.py` (`run_sweep_1000.log`), and N = 50 and 150 from `delsarte_lp.py` with `solver="highs"`, whose only HiGHS path is `linprog(method="highs-ipm")` (`delsarte_lp.py:124`; `run_highs_50_250.log`). So the LP algorithm differs in every row, but the library (scipy's HiGHS) differs only for N = 100.
- Variables: R(1..N−1) ∈ [0, 1]. Objective: maximise ΣR. For fixed k, M(k) is the optimum, subject to P(θ) = k + 2ΣR(d)cos(2πdθ) ≥ 0 on θ = j/(8N), j = 0..4N, plus cutting planes.
- **Cutting planes.** After each solve, P is evaluated on the 64N-point circle grid θ = j/(64N) by FFT. Every local minimum of that grid is polished on the continuous circle: a vectorised golden-section search in its two neighbouring grid cells, then three Newton steps on P′ kept inside the cells. Every polished minimum with P < −10⁻⁷·k becomes a new row, and the LP is solved again until none is left. Cuts are kept when k changes.
- **Root.** g(k) = M(k) − k(k−1)/2 is concave, because M is the optimum of a maximisation LP as a function of its right-hand side k. So Newton's method started to the right of the root, at k = √N + 2N^{1/4} + 1, decreases monotonically to the largest root k*. dM/dk is minus the sum of HiGHS's `ineqlin.marginals`. It converges in 5 Newton steps for each N, with |g(k*)| < 10⁻⁹.

## Command and output

    python3 -I experiments/erdos30/indep_lp.py

Run from the repository root with scipy 1.11.4, numpy 1.26.4, Python 3.12.3 and OpenBLAS, on an AMD EPYC 7R13. It was pinned to one core (`taskset -c 0`, `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`):

    scipy 1.11.4, numpy 1.26.4, Python 3.12.3
        N  floor          k*  RESULTS.md       diff     minP/k 64N  minP/k polish  newt  cuts    sec
       50      9    9.654346     9.65435  -3.72e-06      2.611e-05     -4.948e-08     5    71    0.3 ok
      100     13   13.107681    13.10768   7.69e-07      2.009e-06     -9.166e-08     5   163    1.5 ok
      150     15   15.696790    15.69679   3.26e-07      2.691e-07     -7.427e-08     5   346   12.2 ok
    total 14.0 s; every row: same floor, |k* - RESULTS.md| < 5e-4, min P/k >= -1e-6

**Runtime:** 8.5–14 s wall in four runs, on one core and unpinned (the spread is machine load). That is far under the 10-minute limit. Exit status is 0 if every row passes, 1 otherwise.

Columns:

- `floor` is ⌊k*⌋ = k_LP.
- `diff` is k* minus the 5-decimal value in `RESULTS.md`.
- `minP/k 64N` is the minimum of P/k at k* over the 64N-point grid θ = j/(64N).
- `minP/k polish` is the minimum over the polished local minima. It is a numerical estimate of the continuum minimum, not a bound.
- `cuts` counts the rows added beyond the 4N+1 starting grid.

**Agreement:** ⌊k*⌋ = 9, 13 and 15, as in `RESULTS.md`. |k* − RESULTS.md| ≤ 3.7·10⁻⁶ in every row. That is within the rounding of the 5-decimal values, so it is 100× inside the 5·10⁻⁴ tolerance. Both min P/k columns are ≥ −10⁻⁶.

**Finer grid** (`--finecheck`, the same run plus a 1024N-point grid at k*, 16× finer than 64N):

    N 50:  min P/k on the 51200-point grid = 3.084e-07
    N 100: min P/k on the 102400-point grid = -2.359e-08
    N 150: min P/k on the 153600-point grid = -4.986e-08

`--verbose` prints every Newton step (k, M, g, g′ and the number of rows).

## Why the cuts are polished (a pitfall worth knowing)

The first draft placed cuts only *at* 64N-grid points. It reported min P/k ≈ 10⁻¹⁵ on that grid, but its k* values came out too large:

| N | k*, cuts on grid points only | − RESULTS.md | k*, polished cuts | − RESULTS.md |
|---|---|---|---|---|
| 50 | 9.654550 | +2.0·10⁻⁴ | 9.654346 | −3.7·10⁻⁶ |
| 100 | 13.107969 | +2.9·10⁻⁴ | 13.107681 | +7.7·10⁻⁷ |
| 150 | 15.697717 | +9.3·10⁻⁴ (fails 5·10⁻⁴) | 15.696790 | +3.3·10⁻⁷ |

P can dip between grid points of spacing 1/(64N), by up to about ½·|P″|·(1/(128N))², where |P″| ≤ 8π²ΣR(d)d². The LP optimum exploits those dips. Measured on the grid-only solutions, the polished minimum of P/k is −8.2·10⁻⁴, −9.7·10⁻⁴ and −1.0·10⁻³ for N = 50, 100, 150. On the grid itself it is about 10⁻¹⁵. A grid-only check therefore **overstates** k*, here by 2–9·10⁻⁴.

The prototype values in the task statement are 9.65445 and 13.10784. They lie between the two columns, which is consistent with a grid-only or partly polished check (this is an inference; that code was not available).

Polishing the minima on the continuum, as `delsarte_lp.py` also does, removes the excess: the values then agree with `RESULTS.md` to about 10⁻⁶.

## Status

- The values k*(50), k*(100), k*(150) in `RESULTS.md` and k_LP = 9, 13, 15 are **reproduced numerically** by a second code path and a different LP algorithm (HiGHS simplex instead of interior point); the library differs only for N = 100, where `RESULTS.md` used `ipm.py` (for N = 50 and 150 it used scipy's HiGHS too, via `highs-ipm`). They feed the fit c_∞ ≈ 0.94 there.
- **Not certified.** Neither the polished minima nor the finer grid bound P between evaluation points. A certificate would need a rigorous lower bound on P, for example from a Lipschitz or derivative bound on each cell, or exact rational arithmetic.
- No Lean files change, so `scripts/check.sh` is unaffected.
