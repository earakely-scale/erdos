import FormalConjectures.ErdosProblems.«30»

/-!
# Erdős Problem 30: Cauchy–Schwarz on the windows `(x, x + T]`

Every `a ∈ A` lies in exactly `T` windows `(x, x + T]` with `x ∈ [-T, max A]`, so the window counts
sum to `|A|·T`, and Cauchy–Schwarz over the `max A + T + 1` windows gives the bound below.
-/

namespace ErdosSwarm.Erdos30

/-- The window counts `c(x) = #{a ∈ A : x < a ≤ x + T}` sum to `|A|·T` over `x ∈ [-T, max A]`. -/
theorem sum_window_card (A : Finset ℕ) (T : ℕ) :
    ∑ x ∈ Finset.Icc (-(T : ℤ)) (A.sup id : ℕ), ((A.filter fun a : ℕ => x < a ∧ (a : ℤ) ≤ x + T).card : ℤ)
      = A.card * T := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  have key : ∀ a ∈ A, (∑ x ∈ Finset.Icc (-(T : ℤ)) (A.sup id : ℕ),
      if x < (a : ℤ) ∧ (a : ℤ) ≤ x + T then (1 : ℤ) else 0) = T := by
    intro a ha
    have haM : a ≤ A.sup id := Finset.le_sup (f := id) ha
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.Icc (-(T : ℤ)) (A.sup id : ℕ)).filter (fun x => x < (a : ℤ) ∧ (a : ℤ) ≤ x + T)
        = Finset.Ico ((a : ℤ) - T) a := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨-, h1, h2⟩; omega
      · rintro ⟨h1, h2⟩
        have : (a : ℤ) ≤ (A.sup id : ℕ) := by exact_mod_cast haM
        refine ⟨⟨by omega, by omega⟩, h2, by omega⟩
    rw [this, Int.card_Ico]
    simp
  rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul]

theorem sq_card_mul_le (A : Finset ℕ) (T : ℕ) (hT : 1 ≤ T) :
    ((A.card * T : ℕ) : ℤ) ^ 2 ≤ ((A.sup id : ℕ) + T + 1) *
      ∑ x ∈ Finset.Icc (-(T : ℤ)) (A.sup id : ℕ), ((A.filter fun a : ℕ => x < a ∧ (a : ℤ) ≤ x + T).card : ℤ) ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc (-(T : ℤ)) (A.sup id : ℕ))
    (f := fun x => ((A.filter fun a : ℕ => x < a ∧ (a : ℤ) ≤ x + T).card : ℤ))
  rw [sum_window_card, Int.card_Icc] at hcs
  have hc : (((A.sup id : ℕ) : ℤ) + 1 - -(T : ℤ)).toNat = A.sup id + T + 1 := by omega
  rw [hc] at hcs
  push_cast at hcs ⊢
  exact hcs

end ErdosSwarm.Erdos30
