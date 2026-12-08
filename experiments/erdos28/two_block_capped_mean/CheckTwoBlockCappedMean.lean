import ErdosSwarm

/-! # Lower representation means and large prefixes under a cap -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

variable (A : Set ℕ) (hA : (A + A)ᶜ.Finite)

example {M : ℕ} (hM : 4 ≤ M) (hcap : ∀ s, sumRep A s ≤ M) {b : ℝ}
    (hb : b < 2 + (4 - 5 * (Real.sqrt 3 - 1)) / (3 * (Real.sqrt 3 - 1) * M - 2)) :
    ∀ᶠ X : ℕ in atTop, b ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X :=
  eventually_le_sumRep_mean_of_cap_twoBlock A hA hM hcap hb

example {M : ℕ} (hM : 4 ≤ M) (hcap : ∀ s, sumRep A s ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hcb : c ^ 2 < (4 / Real.pi) *
      (2 + (4 - 5 * (Real.sqrt 3 - 1)) / (3 * (Real.sqrt 3 - 1) * M - 2))) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < ((A ∩ Set.Iio n).ncard : ℝ) :=
  frequently_prefixCount_gt_of_sumRep_cap_twoBlock A hA hM hcap hc hcb

-- Since 97² = 3·56² + 1, the cap-four threshold is strictly above 41/20.
example (hcap : ∀ s, sumRep A s ≤ 4) :
    ∀ᶠ X : ℕ in atTop, (41 / 20 : ℝ) ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X := by
  apply eventually_le_sumRep_mean_of_cap_twoBlock A hA (le_refl 4) hcap
  have hlo : (3 / 2 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 3 < 97 / 56 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden : 0 < 3 * (Real.sqrt 3 - 1) * (4 : ℝ) - 2 := by linarith only [hlo]
  have h : (1 / 20 : ℝ) < (4 - 5 * (Real.sqrt 3 - 1)) / (3 * (Real.sqrt 3 - 1) * 4 - 2) :=
    (lt_div_iff₀ hden).mpr (by linarith only [hhi])
  push_cast
  linarith only [h]

#print axioms eventually_le_sumRep_mean_of_excess
#print axioms eventually_le_sumRep_mean_of_cap_twoBlock
#print axioms frequently_prefixCount_gt_of_sumRep_cap_twoBlock
