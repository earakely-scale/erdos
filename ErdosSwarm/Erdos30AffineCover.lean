import Mathlib.FieldTheory.Finite.Basic

/-!
# Covering a punctured affine plane

Over a field with `q` elements, affine linear forms that are nonzero at the origin and
together vanish at every other point of the plane number at least `2 * (q - 1)`.
The proof sums the product of the forms over the plane: a product of too few forms has
sum zero, while only the origin contributes to the sum.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- A product of affine forms times a monomial sums to zero over the plane when the total
degree is less than `2 * (q - 1)`. -/
theorem sum_prod_affine_mul_pow_eq_zero {F ι : Type*} [Field F] [Fintype F]
    (a b c : ι → F) (s : Finset ι) (u v : ℕ)
    (hs : s.card + u + v < 2 * (Fintype.card F - 1)) :
    ∑ x : F, ∑ y : F, (∏ i ∈ s, (a i * x + b i * y + c i)) * (x ^ u * y ^ v) = 0 := by
  classical
  induction s using Finset.induction_on generalizing u v with
  | empty =>
    simp only [prod_empty, one_mul, ← mul_sum, ← sum_mul]
    rw [card_empty] at hs
    rcases lt_or_ge u (Fintype.card F - 1) with hu | hu
    · rw [FiniteField.sum_pow_lt_card_sub_one F u hu, zero_mul]
    · rw [FiniteField.sum_pow_lt_card_sub_one F v (by omega), mul_zero]
  | insert j s hj ih =>
    rw [card_insert_of_notMem hj] at hs
    have h₁ := ih (u + 1) v (by omega)
    have h₂ := ih u (v + 1) (by omega)
    have h₃ := ih u v (by omega)
    calc
      _ = a j * (∑ x : F, ∑ y : F,
            (∏ i ∈ s, (a i * x + b i * y + c i)) * (x ^ (u + 1) * y ^ v)) +
          b j * (∑ x : F, ∑ y : F,
            (∏ i ∈ s, (a i * x + b i * y + c i)) * (x ^ u * y ^ (v + 1))) +
          c j * (∑ x : F, ∑ y : F,
            (∏ i ∈ s, (a i * x + b i * y + c i)) * (x ^ u * y ^ v)) := by
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [prod_insert hj]
        ring
      _ = 0 := by rw [h₁, h₂, h₃]; ring

/-- Affine forms that do not vanish at the origin but together vanish at every other point
of the affine plane over a field with `q` elements number at least `2 * (q - 1)`. -/
theorem affine_cover_card_le {F ι : Type*} [Field F] [Fintype F] (s : Finset ι) (a b c : ι → F)
    (hc : ∀ i ∈ s, c i ≠ 0)
    (h : ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → ∃ i ∈ s, a i * x + b i * y + c i = 0) :
    2 * (Fintype.card F - 1) ≤ s.card := by
  by_contra! hlt
  have hsum := sum_prod_affine_mul_pow_eq_zero a b c s 0 0 (by omega)
  simp only [pow_zero, mul_one] at hsum
  rw [Fintype.sum_eq_single 0, Fintype.sum_eq_single 0] at hsum
  · simp only [mul_zero, zero_add] at hsum
    exact prod_ne_zero_iff.mpr hc hsum
  · intro y hy
    exact prod_eq_zero_iff.mpr (h 0 y (Or.inr hy))
  · intro x hx
    exact sum_eq_zero fun y _ => prod_eq_zero_iff.mpr (h x y (Or.inl hx))

end ErdosSwarm.Erdos30
