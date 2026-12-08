import ErdosSwarm

/-! # Four-adic witnesses and signed first-moment excess for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset Real
open scoped Pointwise

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (q : ℕ) (hq : 10 ≤ q)
    (hholes : (A + A)ᶜ.ncard ≤ q) :
    let m := 112 * q ^ 2
    ∃ j ≤ m, let X : ℕ := 2 * 4 ^ (m + j) + 1
      (1 / 100 : ℝ) * √((X : ℝ) * log X) ≤
        ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) - 2 * X :=
  exists_four_adic_first_moment_excess A hA q hq hholes

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ q : ℕ in atTop, let m := 112 * q ^ 2
      ∃ j ≤ m, let X : ℕ := 2 * 4 ^ (m + j) + 1
        (1 / 100 : ℝ) * √((X : ℝ) * log X) ≤
          ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) - 2 * X := by
  filter_upwards [eventually_ge_atTop 10, eventually_ge_atTop (A + A)ᶜ.ncard] with q hq hholes
  exact exists_four_adic_first_moment_excess A hA q hq hholes

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∃ᶠ X : ℕ in atTop, (1 / 100 : ℝ) * √((X : ℝ) * log X) ≤
      ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) - 2 * X :=
  frequently_sqrt_mul_log_le_first_moment_excess A hA

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (K : ℝ) :
    ∃ᶠ X : ℕ in atTop, 2 * (X : ℝ) + K * √(X : ℝ) <
      ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) :=
  frequently_two_mul_add_sqrt_lt_first_moment A hA K

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∃ᶠ X : ℕ in atTop, 2 * (X : ℝ) + 10 * √(X : ℝ) <
      ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) :=
  frequently_two_mul_add_sqrt_lt_first_moment A hA 10

#print axioms exists_four_adic_first_moment_excess
#print axioms frequently_sqrt_mul_log_le_first_moment_excess
#print axioms frequently_two_mul_add_sqrt_lt_first_moment
