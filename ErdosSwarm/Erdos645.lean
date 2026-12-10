import Mathlib
import FormalConjectures.ErdosProblems.«645»

/-!
# Erdős #645: monochromatic `x, x + d, x + 2d` with `d > x`

FC `Erdos645.erdos_645` says that every 2-colouring `c : ℕ → Bool` has a monochromatic
progression `x, x + d, x + 2d` with `0 < x < d` (Brown–Landman). We prove it by a finite check.

Every 2-colouring of `{1, …, 46}` contains such a progression, and the 22 points
`1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 24, 25, 30, 37, 46` already force one
through the 35 progressions among them listed in `no_good_colouring`. The proof splits on the
colours of `1, 5, 13, 15, 4`; in each of the 32 branches `simp_all` propagates the forced colours
(two equal colours in a progression force the third) until a progression is monochromatic.

The bound 46 is sharp: colouring `[1, 4]` and `[17, 29]` true and `[5, 16]`, `[30, 45]` false gives
no such progression inside `{1, …, 45}` (`sharp_colouring_45`).
-/

namespace ErdosSwarm.Erdos645

/-- No colouring makes every progression `x, x + d, x + 2d` with `0 < x < d` non-monochromatic:
35 progressions inside `{1, …, 46}` already rule it out. -/
theorem no_good_colouring (c : ℕ → Bool)
    (h : ∀ x d, 0 < x → x < d → ¬ (c x = c (x + d) ∧ c (x + d) = c (x + 2 * d))) : False := by
  have t0 := h 1 2 (by norm_num) (by norm_num)
  have t1 := h 1 3 (by norm_num) (by norm_num)
  have t2 := h 1 4 (by norm_num) (by norm_num)
  have t3 := h 1 6 (by norm_num) (by norm_num)
  have t4 := h 1 7 (by norm_num) (by norm_num)
  have t5 := h 1 8 (by norm_num) (by norm_num)
  have t6 := h 1 9 (by norm_num) (by norm_num)
  have t7 := h 1 10 (by norm_num) (by norm_num)
  have t8 := h 1 12 (by norm_num) (by norm_num)
  have t9 := h 1 18 (by norm_num) (by norm_num)
  have t10 := h 2 3 (by norm_num) (by norm_num)
  have t11 := h 2 6 (by norm_num) (by norm_num)
  have t12 := h 2 7 (by norm_num) (by norm_num)
  have t13 := h 2 11 (by norm_num) (by norm_num)
  have t14 := h 2 14 (by norm_num) (by norm_num)
  have t15 := h 2 22 (by norm_num) (by norm_num)
  have t16 := h 3 4 (by norm_num) (by norm_num)
  have t17 := h 3 5 (by norm_num) (by norm_num)
  have t18 := h 3 6 (by norm_num) (by norm_num)
  have t19 := h 3 7 (by norm_num) (by norm_num)
  have t20 := h 3 8 (by norm_num) (by norm_num)
  have t21 := h 3 11 (by norm_num) (by norm_num)
  have t22 := h 4 5 (by norm_num) (by norm_num)
  have t23 := h 4 6 (by norm_num) (by norm_num)
  have t24 := h 4 10 (by norm_num) (by norm_num)
  have t25 := h 4 13 (by norm_num) (by norm_num)
  have t26 := h 4 21 (by norm_num) (by norm_num)
  have t27 := h 5 6 (by norm_num) (by norm_num)
  have t28 := h 5 8 (by norm_num) (by norm_num)
  have t29 := h 5 10 (by norm_num) (by norm_num)
  have t30 := h 5 16 (by norm_num) (by norm_num)
  have t31 := h 7 9 (by norm_num) (by norm_num)
  have t32 := h 8 11 (by norm_num) (by norm_num)
  have t33 := h 11 13 (by norm_num) (by norm_num)
  have t34 := h 14 16 (by norm_num) (by norm_num)
  simp only [Nat.reduceAdd, Nat.reduceMul] at *
  cases h1 : c 1 <;> cases h5 : c 5 <;> cases h13 : c 13 <;> cases h15 : c 15 <;>
    cases h4 : c 4 <;> simp_all

/-- FC `Erdos645.erdos_645`: every 2-colouring of `ℕ` has a monochromatic `x, x + d, x + 2d`
with `0 < x < d`. -/
theorem exists_mono (c : ℕ → Bool) :
    ∃ x d, 0 < x ∧ x < d ∧ (∃ C, c x = C ∧ c (x + d) = C ∧ c (x + 2 * d) = C) := by
  by_contra hne
  exact no_good_colouring c fun x d hx hxd ⟨e1, e2⟩ =>
    hne ⟨x, d, hx, hxd, c x, rfl, e1.symm, (e1.trans e2).symm⟩

/-- The colouring of `{1, …, 45}` showing that 46 is needed: `[1, 4]` and `[17, 29]` true,
`[5, 16]` and `[30, 45]` false. -/
def sharpColour (n : ℕ) : Bool := decide (n ≤ 4 ∨ (17 ≤ n ∧ n ≤ 29))

/-- `sharpColour` has no monochromatic `x, x + d, x + 2d` with `0 < x < d` and `x + 2d ≤ 45`
(kernel check over `x, d < 46`). -/
theorem sharp_colouring_45_fin :
    ∀ x d : Fin 46, 0 < x.val → x.val < d.val → x.val + 2 * d.val ≤ 45 →
    ¬ (sharpColour x = sharpColour (x + d : ℕ) ∧
      sharpColour (x + d : ℕ) = sharpColour (x + 2 * d : ℕ)) := by
  decide +kernel

/-- The bound 46 in `no_good_colouring` is sharp: `sharpColour` has no monochromatic
`x, x + d, x + 2d` with `0 < x < d` inside `{1, …, 45}`. -/
theorem sharp_colouring_45 (x d : ℕ) (hx : 0 < x) (hxd : x < d) (h45 : x + 2 * d ≤ 45) :
    ¬ (sharpColour x = sharpColour (x + d) ∧ sharpColour (x + d) = sharpColour (x + 2 * d)) :=
  sharp_colouring_45_fin ⟨x, by omega⟩ ⟨d, by omega⟩ hx hxd h45

end ErdosSwarm.Erdos645
