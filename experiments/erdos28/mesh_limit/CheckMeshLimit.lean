import ErdosSwarm

/-! # Root-import checks: the finite-mesh coefficient for Erdős problem 28 tends to `π/4` -/

open ErdosSwarm.Erdos28 Filter Finset Topology
open scoped Pointwise

-- The exact limit, with the coefficient written out (natural subtraction in `q - j`).
example : Tendsto (fun q : ℕ => (∑ j ∈ range q, (Real.sqrt (j + 1) - Real.sqrt j) *
    Real.sqrt (q - j : ℕ)) / q) atTop (𝓝 (Real.pi / 4)) :=
  tendsto_meshCoeff_div

-- Explicit two-sided bound behind the limit.
example {q : ℕ} (hq : 0 < q) :
    Real.pi / 4 ≤ meshCoeff q / q ∧ meshCoeff q / q ≤ Real.pi / 4 + 1 / Real.sqrt q :=
  ⟨pi_div_four_le_meshCoeff_div hq, meshCoeff_div_le hq⟩

-- Every coefficient below `√(8/π)`, for an arbitrary cofinite additive basis.
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {c : ℝ} (hc : 0 ≤ c)
    (hlt : c < Real.sqrt (8 / Real.pi)) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < ((A ∩ Set.Iio n).ncard : ℝ) :=
  frequently_prefixCount_gt_of_lt_sqrt A hA hc hlt

-- The squared form of the hypothesis.
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {c : ℝ} (hc : 0 ≤ c)
    (hc8 : c ^ 2 < 8 / Real.pi) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < ((A ∩ Set.Iio n).ncard : ℝ) :=
  frequently_prefixCount_gt_of_sq_lt A hA hc hc8

-- `c = 31/20` lies below `√(8/π)`, using `π < 3.15`.
theorem thirtyOne_twentieths_lt_sqrt : (31 / 20 : ℝ) < Real.sqrt (8 / Real.pi) := by
  apply Real.lt_sqrt_of_sq_lt
  rw [lt_div_iff₀ Real.pi_pos]
  have := Real.pi_lt_d2
  norm_num at this ⊢
  linarith

-- Hence `|A ∩ [0,n)| > (31/20) √n` infinitely often for every cofinite additive basis.
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∃ᶠ n : ℕ in atTop, (31 / 20 : ℝ) * Real.sqrt n < ((A ∩ Set.Iio n).ncard : ℝ) :=
  frequently_prefixCount_gt_of_lt_sqrt A hA (by norm_num) thirtyOne_twentieths_lt_sqrt

-- The four-cell mesh alone does not reach `c = 31/20`: `(31/20)² · meshCoeff 4 ≥ 2 · 4`.
example : ¬ ((31 / 20 : ℝ) ^ 2 * meshCoeff 4 < 2 * (4 : ℕ)) := by
  rw [meshCoeff_four, not_lt]
  have h6 : (61 / 25 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : Real.sqrt 3 < (7 / 4 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  norm_num
  nlinarith

-- Consistency at `q = 4` with the four-block closed form: `π ≤ 2 + 2√6 − 2√3`.
example : Real.pi ≤ 2 + 2 * Real.sqrt 6 - 2 * Real.sqrt 3 := by
  have h := pi_div_four_le_meshCoeff_div (q := 4) (by norm_num)
  rw [meshCoeff_four] at h
  norm_num at h
  linarith

#print axioms tendsto_meshCoeff_div
#print axioms pi_div_four_le_meshCoeff_div
#print axioms meshCoeff_div_le
#print axioms frequently_prefixCount_gt_of_lt_sqrt
#print axioms frequently_prefixCount_gt_of_sq_lt
