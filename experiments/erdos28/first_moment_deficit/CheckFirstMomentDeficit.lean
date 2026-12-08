import ErdosSwarm

/-! # Signed first-moment deficit bounds for a cofinite additive basis -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset Real
open scoped Pointwise

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {c : ℝ} (hc : √2 - 1 < c) :
    ∀ᶠ X : ℕ in atTop, 2 * (X : ℝ) - c * √(X : ℝ) ≤
      ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) :=
  eventually_two_mul_sub_sqrt_le_sum_sumRep A hA hc

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {c : ℝ}
    (hc : (2 - √(8 / π)) / √2 < c) :
    ∃ᶠ X : ℕ in atTop, 2 * (X : ℝ) - c * √(X : ℝ) ≤
      ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) :=
  frequently_two_mul_sub_sqrt_le_sum_sumRep A hA hc

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, 2 * (X : ℝ) - (1 / 2) * √(X : ℝ) ≤
      ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) := by
  apply eventually_two_mul_sub_sqrt_le_sum_sumRep A hA
  have h : √2 < (3 / 2 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∃ᶠ X : ℕ in atTop, 2 * (X : ℝ) - (1 / 3) * √(X : ℝ) ≤
      ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) := by
  apply frequently_two_mul_sub_sqrt_le_sum_sumRep A hA
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < √2)).mpr
  have hs : (7 / 5 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hπ : (31 / 20 : ℝ) < √(8 / π) := by
    apply Real.lt_sqrt_of_sq_lt
    apply (lt_div_iff₀ Real.pi_pos).mpr
    linarith only [Real.pi_lt_d2]
  linarith

#print axioms eventually_two_mul_sub_sqrt_le_sum_sumRep
#print axioms frequently_two_mul_sub_sqrt_le_sum_sumRep
