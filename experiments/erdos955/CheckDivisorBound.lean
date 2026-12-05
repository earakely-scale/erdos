import ErdosSwarm

/-! Root-import checks for the divisor bound used in the aliquot-preimage estimates. -/

namespace CheckDivisorBound

open ErdosSwarm.Erdos955

example {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ :=
  exists_divisors_card_le_mul_rpow hδ

-- The pointwise and cutoff estimates can be used together with one witness.
example {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ) ∧
      (∀ X n : ℕ, 1 ≤ n → n ≤ X → (n.divisors.card : ℝ) ≤ C * (X : ℝ) ^ δ) := by
  obtain ⟨C, hC, h⟩ := exists_divisors_card_le_cutoff_rpow hδ
  exact ⟨C, hC, fun n hn => h n n hn le_rfl, h⟩

example : (1 : ℕ).divisors.card = 1 := by simp

example {p : ℕ} (hp : p.Prime) (k : ℕ) : (p ^ k).divisors.card = k + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

#print axioms exists_divisors_card_le_mul_rpow
#print axioms exists_divisors_card_le_cutoff_rpow

end CheckDivisorBound
