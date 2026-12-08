import ErdosSwarm

/-! # Reflection and localized representation counts for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

example (A : Set ℕ) (s : ℕ) :
    (sumRep A s).choose 2 ≤ ∑ t ∈ range s, sumRep A t :=
  choose_sumRep_two_le_sum_lt A s

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {K a b d : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 < b) (hb₁ : b ≤ 1) (hd : 0 < d)
    (hleft : 4 * a < d ^ 2) (hright : 3 * d * (K + Real.sqrt 2) < b) :
    ∀ᶠ X : ℕ in atTop, ((∑ t ∈ range X, sumRep A t : ℕ) : ℝ) ≤ 2 * X + K * Real.sqrt X →
      ∃ s : ℕ, a * X < s ∧ (s : ℝ) < b * X ∧ d * Real.sqrt X < sumRep A s :=
  eventually_exists_large_sumRep_in_interval A hA hK ha hb hb₁ hd hleft hright

example (A : Set ℕ) : (sumRep A 0).choose 2 = 0 := by
  simpa using choose_sumRep_two_le_sum_lt A 0

-- The three representations of 2 give all three ordered pairs with sums below 2.
example : let A : Set ℕ := (range 3 : Finset ℕ)
    sumRep A 2 = 3 ∧ (sumRep A 2).choose 2 = ∑ t ∈ range 2, sumRep A t := by
  dsimp only
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, ((∑ t ∈ range X, sumRep A t : ℕ) : ℝ) ≤ 2 * X →
      ∃ s : ℕ, (1 / 100 : ℝ) * X < s ∧ s < X ∧ (2 / 9 : ℝ) * Real.sqrt X < sumRep A s := by
  have hright : 3 * (2 / 9 : ℝ) * (0 + Real.sqrt 2) < 1 := by
    have h : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
    linarith
  simpa only [zero_mul, add_zero, one_mul, Nat.cast_lt] using
    eventually_exists_large_sumRep_in_interval A hA (K := 0) (a := 1 / 100) (b := 1) (d := 2 / 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hright

#print axioms choose_sumRep_two_le_sum_lt
#print axioms eventually_exists_large_sumRep_in_interval
