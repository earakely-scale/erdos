import ErdosSwarm

/-! Restate both frequency statements, the implication from the ψ hypothesis, late witnesses at
`ε = 1/10` in ratio and prefix-mean form, and the bracketing `p_n ≤ X < p_(n+1)` at `X = 10`. -/

open Filter Finset
open ErdosSwarm.Erdos5

namespace CheckPrefixMean

-- The two unconditional statements, for every real `ε > 0`.
example : ∀ ε > (0 : ℝ),
    ∃ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) / (n * Real.log n) ≤ 1 + ε :=
  fun _ hε => frequently_nth_prime_div_le hε

example : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε :=
  fun _ hε => frequently_normalizedGapMean_le hε

-- The implication from the step-1 hypothesis, written out in full.
example (hψ : ∀ ε > (0 : ℝ), ∃ᶠ X : ℕ in atTop, (1 - ε) * X ≤ Chebyshev.psi X) :
    ∀ ε > (0 : ℝ), (∃ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) / (n * Real.log n) ≤ 1 + ε) ∧
      ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε :=
  fun _ hε => ⟨frequently_nth_prime_div_le_of_psi hψ hε,
    frequently_normalizedGapMean_le_of_psi hψ hε⟩

-- The step-1 result supplies that hypothesis.
example : ∀ ε > (0 : ℝ), ∃ᶠ X : ℕ in atTop, (1 - ε) * X ≤ Chebyshev.psi X :=
  fun _ hε => frequently_one_sub_mul_le_psi hε

-- Arbitrarily late witnesses at ε = 1/10 for the normalized indexed prime.
example (B : ℕ) : ∃ n ≥ B, (Nat.nth Nat.Prime n : ℝ) / (n * Real.log n) ≤ 11 / 10 := by
  have h := frequently_atTop.mp (frequently_nth_prime_div_le (by norm_num : 0 < (1 / 10 : ℝ))) B
  norm_num at h ⊢
  exact h

-- Arbitrarily late witnesses at ε = 1/10 for the prefix mean of the normalized gaps.
example (B : ℕ) : ∃ N ≥ B, normalizedGapMean N ≤ 11 / 10 := by
  have h := frequently_atTop.mp
    (frequently_normalizedGapMean_le (by norm_num : 0 < (1 / 10 : ℝ))) B
  norm_num at h ⊢
  exact h

-- The same witnesses with the prefix mean unfolded down to FC's `normalizedGap` and `primeGap`:
-- the mean over the indices `0 ≤ n < N` of `(p_(n+1) - p_n) / log n`.
example (B : ℕ) : ∃ N ≥ B, (∑ n ∈ range N, (_root_.Erdos5.normalizedGap n)) / N ≤ 11 / 10 :=
  frequently_atTop.mp (frequently_normalizedGapMean_le (by norm_num : 0 < (1 / 10 : ℝ)))
    B |>.imp fun N ⟨hN, h⟩ => ⟨hN, by norm_num [normalizedGapMean] at h ⊢; linarith⟩

example (B : ℕ) : ∃ N ≥ B,
    (∑ n ∈ range N, ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) /
      Real.log n) / N ≤ 11 / 10 := by
  obtain ⟨N, hN, h⟩ := frequently_atTop.mp
    (frequently_normalizedGapMean_le (by norm_num : 0 < (1 / 10 : ℝ))) B
  exact ⟨N, hN, le_of_eq_of_le rfl (h.trans (by norm_num))⟩

-- The bracketing used in the proof: π(10) = 4, so with n = 3, p_3 = 7 ≤ 10 < 11 = p_4.
example : Nat.primeCounting 10 = 4 := by decide

example : Nat.nth Nat.Prime 3 ≤ 10 ∧ 10 < Nat.nth Nat.Prime 4 :=
  nth_prime_le_and_lt_of_primeCounting (by decide)

example : Nat.nth Nat.Prime 3 = 7 ∧ Nat.nth Nat.Prime 4 = 11 :=
  ⟨Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven⟩

#print axioms frequently_nth_prime_div_le
#print axioms frequently_normalizedGapMean_le
#print axioms frequently_nth_prime_div_le_of_psi
#print axioms frequently_normalizedGapMean_le_of_psi

end CheckPrefixMean
