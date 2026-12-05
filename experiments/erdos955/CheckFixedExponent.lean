import ErdosSwarm

/-! # Root-import checks for fixed exponents below one half in Erdős problem 955 -/

namespace CheckFixedExponent

open Finset Filter ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical

example (A : Set ℕ) (β : ℝ) (hβ : β < 1 / 2)
    (hA : ∀ᶠ t : ℕ in atTop, (Nat.count (· ∈ A) t : ℝ) ≤ (t : ℝ) ^ β) :
    {n : ℕ | s n ∈ A}.HasDensity 0 :=
  preimage_hasDensity_zero_of_exponent_lt_half hβ hA

example (A : Set ℕ)
    (hA : ∀ᶠ t : ℕ in atTop, (Nat.count (· ∈ A) t : ℝ) ≤ (t : ℝ) ^ (1 / 3 : ℝ)) :
    {n : ℕ | s n ∈ A}.HasDensity 0 :=
  preimage_hasDensity_zero_of_cube_root hA

example (L K X a : ℕ) (hLX : L ^ 2 ≤ X) (ha : 0 < a) (U : ℝ) (hU : 0 ≤ U)
    (hdiv : ∀ e : ℕ, 0 < e → e ≤ X → (e.divisors.card : ℝ) ≤ U) :
    (((Ioc 0 X).filter fun n => GoodFactorizationInput L K n ∧ s n = a).card : ℝ) ≤
      X.sqrt + (L : ℝ) * ((K : ℝ) ^ 2 * Real.sqrt X * U) * a.divisors.card *
        (harmonic X.sqrt : ℝ) :=
  card_goodFactorizationInput_fiber_le hLX ha hU hdiv

-- The cube-root case applies to the infinite set of positive cubes.
example : {n : ℕ | ∃ k : ℕ, 0 < k ∧ k ^ 3 = s n}.HasDensity 0 := by
  let A : Set ℕ := {a | ∃ k : ℕ, 0 < k ∧ k ^ 3 = a}
  apply preimage_hasDensity_zero_of_cube_root (A := A)
  refine .of_forall fun t => ?_
  let R := ⌊(t : ℝ) ^ (1 / 3 : ℝ)⌋₊
  have hsub : (range t).filter (· ∈ A) ⊆ (Ioc 0 R).image (· ^ 3) := by
    intro a ha
    obtain ⟨hat, k, hk, hka⟩ := mem_filter.mp ha
    have hkt : k ^ 3 ≤ t := hka ▸ (mem_range.mp hat).le
    have hkR : k ≤ R := by
      apply Nat.le_floor
      rw [one_div]
      apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg k) (Nat.cast_nonneg t)
        (by norm_num : (0 : ℝ) < 3)).mpr
      exact_mod_cast hkt
    exact mem_image.mpr ⟨k, mem_Ioc.mpr ⟨hk, hkR⟩, hka⟩
  rw [Nat.count_eq_card_filter_range]
  calc
    _ ≤ ((Ioc 0 R).card : ℝ) := Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)
    _ ≤ _ := by
      simpa only [Nat.card_Ioc, Nat.sub_zero] using
        (Nat.floor_le (by positivity : 0 ≤ (t : ℝ) ^ (1 / 3 : ℝ)))

-- At X = 16 and C = 1 the output s(12) lands exactly on the inclusive endpoint.
private def fiberBelow (T : ℕ) :=
  (range 16).filter fun n => 1 < s n ∧ s n < T ∧ s n = 16

example : fiberBelow 17 = {12} := by decide +kernel
example : fiberBelow 16 = ∅ := by decide +kernel

#print axioms card_goodFactorizationInput_fiber_le
#print axioms preimage_hasDensity_zero_of_exponent_lt_half
#print axioms preimage_hasDensity_zero_of_cube_root

end CheckFixedExponent
