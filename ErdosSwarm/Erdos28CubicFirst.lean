import ErdosSwarm.Erdos28PowerMoments

/-!
# Cubic and first means of ordered representations

For even `m ≥ 2` the polynomial `(r - 2)(r - m)(r - m - 2)` is
nonnegative at every even count `r ≥ 2`. Its three roots give the
coefficients of an affine comparison between the cubic moment, the first
moment and the weighted excess. For a cofinite additive basis the
one-third lower bound on weighted excess yields a family of inequalities
between the two means at the same cutoff.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Classical Pointwise Topology

/-- The slack in the affine comparison factors at three representation counts. -/
theorem cubic_first_slack (r m : ℤ) :
    r ^ 3 + (m * (m + 2) - 4) * (r - 2) - 8 - (2 * m + 4) * (r * (r - 2)) =
      (r - 2) * (r - m) * (r - (m + 2)) := by ring

private theorem scalar_cubic_first_comparison {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (r : ℕ) :
    let H := m * (m + 2) - 4
    8 + 2 * H + (2 * m + 4) * (r * (r - 2)) ≤ r ^ 3 + H * r +
      (if r = 0 then 8 + 2 * H else 0) + (if Odd r then 7 + H else 0) := by
  dsimp only
  by_cases hr : 2 ≤ r
  · rw [if_neg (by omega : r ≠ 0), add_zero]
    have hH : 4 ≤ m * (m + 2) := Nat.mul_le_mul hm (by omega : 2 ≤ m + 2)
    by_cases hmid : r = m + 1
    · subst r
      obtain ⟨a, ha⟩ := heven
      rw [if_pos (show Odd (m + 1) from ⟨a, by omega⟩)]
      zify [hH, hr]
      have hid := cubic_first_slack ((m : ℤ) + 1) m
      nlinarith only [hid, sq_nonneg (m : ℤ), (by exact_mod_cast hm : (2 : ℤ) ≤ m)]
    · apply le_trans _ (Nat.le_add_right ..)
      have hsign : (0 : ℤ) ≤ (r - 2) * ((r : ℤ) - m) * (r - (m + 2)) := by
        rcases le_or_gt r m with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) (by omega)
        · exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      zify [hH, hr]
      linarith only [cubic_first_slack r m, hsign]
  · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · simp [Nat.odd_iff]
    · simp
      omega

/-- Finite cubic and first moment comparison. The losses count missing
targets and targets with odd representation count below the same cutoff. -/
theorem cubic_first_moment_comparison (A : Set ℕ) (X : ℕ) {m : ℕ} (hm : 2 ≤ m)
    (heven : Even m) :
    let H := m * (m + 2) - 4
    (8 + 2 * H) * X + (2 * m + 4) * representationExcessMass A X ≤
      (∑ s ∈ range X, sumRep A s ^ 3) + H * (∑ s ∈ range X, sumRep A s) +
        (8 + 2 * H) * ((range X).filter (fun s => sumRep A s = 0)).card +
        (7 + H) * ((range X).filter (fun s => Odd (sumRep A s))).card := by
  let H := m * (m + 2) - 4
  simpa only [sumRep_eq_zero_iff_not_mem_add, sum_add_distrib, ← mul_sum] using
    sum_excess_comparison A X (8 + 2 * H) (2 * m + 4) (7 + H) (fun r => r ^ 3 + H * r)
      (scalar_cubic_first_comparison hm heven)

/-- For a cofinite basis, each level below `8 + (2m + 4)/3` eventually
lower-bounds the cubic mean plus `(m(m+2) - 4)` times the first mean above two. -/
theorem eventually_le_cubic_add_first_mean (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {b : ℝ} (hb : b < 8 + (2 * (m : ℝ) + 4) / 3) :
    ∀ᶠ X : ℕ in atTop, b ≤ ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X +
      ((m : ℝ) * (m + 2) - 4) * (((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X - 2) := by
  let H := m * (m + 2) - 4
  have hH : (H : ℝ) = (m : ℝ) * (m + 2) - 4 := by
    simp [H, Nat.cast_sub (Nat.mul_le_mul hm (by omega : 2 ≤ m + 2) : 4 ≤ m * (m + 2))]
  have hcost (r : ℕ) : r ≤ r ^ 3 + H * r :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) r).trans (Nat.le_add_right ..)
  have hmean := eventually_le_sumRep_mean_of_comparison A hA (fun r => r ^ 3 + H * r) hcost
    (8 + 2 * H) (2 * m + 4) 1 (7 + H) (fun X => by
      simpa only [one_mul, sum_add_distrib, ← mul_sum, sumRep_eq_zero_iff_not_mem_add] using
        cubic_first_moment_comparison A X hm heven)
    (c := b + 2 * (H : ℝ)) (by push_cast; linarith only [hb])
  filter_upwards [hmean] with X hX
  simp only [sum_add_distrib, ← mul_sum, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc] at hX
  rw [← hH]
  linarith only [hX]

end ErdosSwarm.Erdos28
