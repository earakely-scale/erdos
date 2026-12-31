import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Moment relations among the holes of an affine line cover

After choosing a covering line as the line at infinity, a product of affine
forms vanishes outside the holes. Its low moments vanish as well, giving a
dependence among the evaluation rows at those holes. This is the affine
version of the interpolation step in the ternary Singer gap argument for
Erdős #30. The argument for the bound on gaps is separate.
-/

namespace ErdosSwarm.Erdos30

open Finset

variable {F ι : Type*} [Field F] [Fintype F] (s : Finset ι) (a b c : ι → F)

private theorem sum_affine_moment_eq_zero (u v : ℕ)
    (h : s.card + u + v < 2 * (Fintype.card F - 1)) :
    ∑ x : F, ∑ y : F, x ^ u * y ^ v * ∏ i ∈ s, (a i * x + b i * y + c i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing u v with
  | empty =>
    simp only [card_empty] at h
    simp only [prod_empty, mul_one, ← mul_sum, ← sum_mul]
    rcases show u < Fintype.card F - 1 ∨ v < Fintype.card F - 1 by omega with h | h
    · rw [FiniteField.sum_pow_lt_card_sub_one F u h, zero_mul]
    · rw [FiniteField.sum_pow_lt_card_sub_one F v h, mul_zero]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h
    have step (x y : F) :
        x ^ u * y ^ v * ∏ j ∈ insert i s, (a j * x + b j * y + c j) =
          a i * (x ^ (u+1) * y ^ v * ∏ j ∈ s, (a j * x + b j * y + c j)) +
          b i * (x ^ u * y ^ (v+1) * ∏ j ∈ s, (a j * x + b j * y + c j)) +
          c i * (x ^ u * y ^ v * ∏ j ∈ s, (a j * x + b j * y + c j)) := by
      rw [prod_insert hi, pow_succ, pow_succ]
      ring
    simp only [step, sum_add_distrib, ← mul_sum]
    rw [ih (u+1) v (by omega), ih u (v+1) (by omega), ih u v (by omega)]
    simp

/-- Any set containing the holes supports the full moment sum of the product. -/
theorem sum_hole_moment_eq_zero (U : Finset (F × F))
    (hU : ∀ x y : F, (∏ i ∈ s, (a i * x + b i * y + c i)) ≠ 0 → (x, y) ∈ U)
    (d : ℕ) (hd : s.card + d < 2 * (Fintype.card F - 1))
    (u v : ℕ) (huv : u + v ≤ d) :
    ∑ p ∈ U, p.1 ^ u * p.2 ^ v * ∏ i ∈ s, (a i * p.1 + b i * p.2 + c i) = 0 := by
  rw [sum_subset (subset_univ U) ?_, Fintype.sum_prod_type]
  · exact sum_affine_moment_eq_zero s a b c u v (by omega)
  · rintro ⟨x, y⟩ _ hn
    exact mul_eq_zero_of_right _ (not_ne_iff.mp (mt (hU x y) hn))

/-- If a hole exists, one nontrivial choice of weights annihilates all moments
of total degree at most d simultaneously. -/
theorem exists_hole_moment_weights (U : Finset (F × F))
    (hU : ∀ x y : F, (∏ i ∈ s, (a i * x + b i * y + c i)) ≠ 0 → (x, y) ∈ U)
    (d : ℕ) (hd : s.card + d < 2 * (Fintype.card F - 1))
    (hh : ∃ x y : F, (∏ i ∈ s, (a i * x + b i * y + c i)) ≠ 0) :
    ∃ w : F × F → F, (∃ p ∈ U, w p ≠ 0) ∧
      ∀ u v : ℕ, u + v ≤ d → ∑ p ∈ U, p.1 ^ u * p.2 ^ v * w p = 0 := by
  obtain ⟨x, y, hxy⟩ := hh
  exact ⟨fun p => ∏ i ∈ s, (a i * p.1 + b i * p.2 + c i),
    ⟨(x, y), hU x y hxy, hxy⟩, sum_hole_moment_eq_zero s a b c U hU d hd⟩

end ErdosSwarm.Erdos30
