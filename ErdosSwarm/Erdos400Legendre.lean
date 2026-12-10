import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Erdős problem 400: the 2-adic step of `g_k(n) ≪ log n`

Formal Conjectures defines `g k n` as the largest value of `(a₁ + ⋯ + a_k) - n` over
`a : Fin k → ℕ` with `a₁! ⋯ a_k! ∣ n!`, and states `erdos_400.variants.upper_bound`:
`g_k(n) ≪ log n`. This module proves its first step: if `∏ aᵢ! ∣ n!` then
`∑ aᵢ ≤ n + ∑ s₂(aᵢ)`, where `s₂` is the binary digit sum.

Legendre's formula at `p = 2` (`sub_one_mul_padicValNat_factorial`) gives
`v₂(m!) + s₂(m) = m`. The 2-adic valuation of `∏ aᵢ!` is `∑ v₂(aᵢ!)`, and the divisibility gives
`v₂(∏ aᵢ!) ≤ v₂(n!) ≤ n`.
-/

namespace ErdosSwarm.Erdos400

open Nat

/-- Legendre's formula at `p = 2`: `v₂(m!) + s₂(m) = m`. -/
theorem padicValNat_two_factorial_add_digits (m : ℕ) :
    padicValNat 2 m ! + (Nat.digits 2 m).sum = m := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) m
  have hle := Nat.digit_sum_le 2 m
  simp only [show (2 : ℕ) - 1 = 1 from rfl, one_mul] at h
  omega

/-- The 2-adic valuation of a finite product of factorials is the sum of their valuations. -/
theorem padicValNat_two_prod_factorial {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    padicValNat 2 (∏ i ∈ s, (a i)!) = ∑ i ∈ s, padicValNat 2 (a i)! := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      padicValNat.mul (factorial_ne_zero _) (Finset.prod_ne_zero_iff.2 fun i _ =>
        factorial_ne_zero _), ih]

/-- If `∏ aᵢ! ∣ n!` then `∑ aᵢ ≤ n + ∑ s₂(aᵢ)`. -/
theorem sum_le_add_digits {k n : ℕ} (a : Fin k → ℕ) (h : (∏ i, (a i)!) ∣ n !) :
    ∑ i, a i ≤ n + ∑ i, (Nat.digits 2 (a i)).sum := by
  have hv : padicValNat 2 (∏ i, (a i)!) ≤ padicValNat 2 n ! :=
    (padicValNat_dvd_iff_le (p := 2) (factorial_ne_zero n)).1
      ((pow_padicValNat_dvd (p := 2)).trans h)
  rw [padicValNat_two_prod_factorial] at hv
  have hn := padicValNat_two_factorial_add_digits n
  have hsum : ∑ i, a i = ∑ i, padicValNat 2 (a i)! + ∑ i, (Nat.digits 2 (a i)).sum := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (padicValNat_two_factorial_add_digits (a i)).symm
  omega

end ErdosSwarm.Erdos400
