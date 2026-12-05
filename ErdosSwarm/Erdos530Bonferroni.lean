import ErdosSwarm.Erdos530ProjectionMoments
import Mathlib.Data.Nat.Choose.Sum

/-!
# Bonferroni bounds for the mean size of a linear image

The finite inclusion–exclusion step in §2 of
`experiments/erdos530/lower-middle-energy2/box-occupancy/POISSON.md`.
An occupied fibre of size `s` contributes the signed remainder
`(-1)^h * (s-1).choose h` at order `h`. Summing over the image gives an
identity for each map. Averaging it gives the even and odd bounds on mean
occupancy used in equation (4).
-/

namespace ErdosSwarm.Erdos530Bonferroni

open Finset Erdos530Monochromatic Erdos530ProjectionMoments

/-- The first `h` terms of inclusion–exclusion, with the term of order one positive. -/
def bonferroniSum {R : Type*} [Ring R] (h : ℕ) (C : ℕ → R) : R :=
  ∑ k ∈ range h, (-1 : R) ^ k * C (k + 1)

private theorem fibre_remainder {s : ℕ} (hs : 0 < s) (h : ℕ) :
    1 - bonferroniSum h (fun j => (s.choose j : ℤ)) =
      (-1 : ℤ) ^ h * (s - 1).choose h := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hid := Int.alternating_sum_range_choose_eq_choose (n := n) (m := h)
  rw [sum_range_succ'] at hid
  simpa only [bonferroniSum, pow_succ, mul_neg_one, neg_mul, sum_neg_distrib,
    pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.succ_sub_one,
    sub_eq_add_neg, add_comm] using hid

section Maps

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
private theorem card_fibre_pos {A : Finset α} {f : α → β} {y : β} (hy : y ∈ A.image f) :
    0 < (fibre A f y).card := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩

/-- Exact signed remainder in the image-size formula at every order, including zero. -/
theorem card_image_sub_bonferroniSum (A : Finset α) (f : α → β) (h : ℕ) :
    ((A.image f).card : ℤ) - bonferroniSum h (fun j => ((monoSubsets A f j).card : ℤ)) =
      (-1 : ℤ) ^ h * ∑ y ∈ A.image f, (((fibre A f y).card - 1).choose h : ℤ) := by
  calc
    _ = ∑ y ∈ A.image f,
          (1 - bonferroniSum h (fun j => ((fibre A f y).card.choose j : ℤ))) := by
      rw [sum_sub_distrib]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      congr 1
      unfold bonferroniSum
      simp_rw [card_monoSubsets A f (Nat.succ_pos _), Nat.cast_sum, mul_sum]
      exact sum_comm
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun y hy => fibre_remainder (card_fibre_pos hy) h

/-- Truncating after at least `A.card` terms already gives the exact image size. -/
theorem bonferroniSum_eq_card_image_of_card_le (A : Finset α) (f : α → β) {h : ℕ}
    (hh : A.card ≤ h) :
    bonferroniSum h (fun j => ((monoSubsets A f j).card : ℤ)) = (A.image f).card := by
  have hz (y : β) (hy : y ∈ A.image f) : (((fibre A f y).card - 1).choose h : ℤ) = 0 := by
    have hle : (fibre A f y).card ≤ A.card := card_le_card (filter_subset _ _)
    have hpos := card_fibre_pos hy
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hid := card_image_sub_bonferroniSum A f h
  rw [sum_eq_zero hz, mul_zero, sub_eq_zero] at hid
  exact hid.symm

/-- An even truncation gives a lower bound for each map. -/
theorem bonferroniSum_even_le_card_image (A : Finset α) (f : α → β) (m : ℕ) :
    bonferroniSum (2 * m) (fun j => ((monoSubsets A f j).card : ℤ)) ≤ (A.image f).card := by
  apply sub_nonneg.mp
  rw [card_image_sub_bonferroniSum, pow_mul, neg_one_sq, one_pow, one_mul]
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- An odd truncation gives an upper bound for each map. -/
theorem card_image_le_bonferroniSum_odd (A : Finset α) (f : α → β) (m : ℕ) :
    ((A.image f).card : ℤ) ≤ bonferroniSum (2 * m + 1) (fun j => ((monoSubsets A f j).card : ℤ)) := by
  apply sub_nonpos.mp
  rw [card_image_sub_bonferroniSum, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
    neg_one_mul, neg_nonpos]
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

end Maps

section LinearMaps

variable (F : Type*) {V : Type*} (W : Type*) [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [Fintype (V →ₗ[F] W)] [DecidableEq W]

/-- Mean image size under the uniform distribution on all linear maps, including zero. -/
noncomputable def meanImageSize (A : Finset V) : ℝ :=
  (∑ L : V →ₗ[F] W, ((A.image L).card : ℝ)) / Fintype.card (V →ₗ[F] W)

variable [DecidableEq V]

/-- The alternating sum of mean collision counts is the mean of the per-map sums. -/
theorem bonferroniSum_meanCollisions (A : Finset V) (h : ℕ) :
    bonferroniSum h (meanCollisions F W A) =
      (∑ L : V →ₗ[F] W, ((bonferroniSum h (fun j => (monoSubsets A L j).card) : ℤ) : ℝ)) /
        Fintype.card (V →ₗ[F] W) := by
  simp only [bonferroniSum, meanCollisions, ← mul_div_assoc, ← sum_div, mul_sum,
    Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [sum_comm]

/-- Even Bonferroni lower bound for the uniform mean image size. -/
theorem bonferroniSum_even_le_meanImageSize (A : Finset V) (m : ℕ) :
    bonferroniSum (2 * m) (meanCollisions F W A) ≤ meanImageSize F W A := by
  rw [bonferroniSum_meanCollisions, meanImageSize]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun L _ => by exact_mod_cast bonferroniSum_even_le_card_image A L m

/-- Odd Bonferroni upper bound for the uniform mean image size. -/
theorem meanImageSize_le_bonferroniSum_odd (A : Finset V) (m : ℕ) :
    meanImageSize F W A ≤ bonferroniSum (2 * m + 1) (meanCollisions F W A) := by
  rw [bonferroniSum_meanCollisions, meanImageSize]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun L _ => by exact_mod_cast card_image_le_bonferroniSum_odd A L m

/-- The averaged identity is exact once the truncation reaches the size of the source set. -/
theorem bonferroniSum_eq_meanImageSize_of_card_le (A : Finset V) {h : ℕ} (hh : A.card ≤ h) :
    bonferroniSum h (meanCollisions F W A) = meanImageSize F W A := by
  rw [bonferroniSum_meanCollisions, meanImageSize]
  congr 1
  exact sum_congr rfl fun L _ => by exact_mod_cast bonferroniSum_eq_card_image_of_card_le A L hh

end LinearMaps
end ErdosSwarm.Erdos530Bonferroni
