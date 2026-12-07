import ErdosSwarm

/-!
# Check: Erdős #670, `erdos_670.variants.dim_one`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos670/dim-one/CheckDimOne.lean`
-/

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos670.erdos_670.variants.dim_one :=
  ErdosSwarm.Results.erdos_670_variants_dim_one

-- The same statement, written out token for token as in FC (lines 76-79 of 670.lean), with
-- `open Erdos670 Filter` so that `HasSeparatedDistances` is FC's `Erdos670.HasSeparatedDistances`.
open Erdos670 Filter in
example :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = n → HasSeparatedDistances A →
        (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) :=
  ErdosSwarm.Results.erdos_670_variants_dim_one

-- Instance: the window `k = 1` recovers the trivial bound `n (n - 1) ≤ 2 diam` for `n ≥ 3`.
open Erdos670 in
example (A : Finset (EuclideanSpace ℝ (Fin 1))) (hA : HasSeparatedDistances A)
    (h3 : 3 ≤ A.card) :
    ((A.card : ℝ) - 1) * A.card ≤ 2 * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) := by
  have h := ErdosSwarm.Erdos670.window_bound_euclidean A hA 1 h3 (by omega)
  have hc : (((A.card - 1) * 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by
    push_cast [Nat.cast_sub (show 1 ≤ A.card by omega)]; ring
  rw [hc] at h
  norm_num at h
  linarith

-- Instance: the window `k = 2` beats `C(10, 2) = 45` for ten points of `ℝ¹`
-- (`M = 16`, `16 · 17 ≤ 6 diam`, so `diam ≥ 136 / 3`).
open Erdos670 in
example (A : Finset (EuclideanSpace ℝ (Fin 1))) (hA : HasSeparatedDistances A)
    (h10 : A.card = 10) : (45 : ℝ) < Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) := by
  have h := ErdosSwarm.Erdos670.window_bound_euclidean A hA 2 (by omega) (by omega)
  rw [h10] at h
  norm_num at h
  linarith

-- Instance of the asymptotic statement at `ε = 1 / 2`.
open Erdos670 Filter in
example : ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = n → HasSeparatedDistances A →
      (n : ℝ) ^ 2 / 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) := by
  filter_upwards [ErdosSwarm.Results.erdos_670_variants_dim_one (1 / 2) (by norm_num)]
    with n hn A hcard hA
  have := hn A hcard hA
  linarith

#print axioms ErdosSwarm.Results.erdos_670_variants_dim_one
#print axioms ErdosSwarm.Erdos670.window_bound_euclidean
