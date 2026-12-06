import ErdosSwarm

/-! Root-import checks for aliquot sums in moving closed intervals. -/

namespace CheckOutputIntervals

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Classical Topology

example {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
      (((Ioc 0 X).filter fun n => |(s n : ℝ) - t| ≤ δ * X).card : ℝ) < ε * X :=
  exists_radius_card_aliquot_output_window_lt hε

example (t w : ℕ → ℝ) (hw : Tendsto (fun X : ℕ => w X / X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ =>
      (((Ioc 0 X).filter fun n => |(s n : ℝ) - t X| ≤ w X).card : ℝ) / X) atTop (𝓝 0) :=
  tendsto_card_aliquot_output_window_div t w hw

-- The whole closed interval [1,3] is counted. Its lower endpoint occurs at
-- five different primes and its upper endpoint occurs at 4.
example : (Ioc 0 12).filter (fun n => |(s n : ℝ) - 2| ≤ 1) = {2, 3, 4, 5, 7, 11} := by
  calc
    _ = (Ioc 0 12).filter (fun n => 1 ≤ s n ∧ s n ≤ 3) := by
      apply filter_congr
      intro n _
      rw [abs_le]
      have : -(1 : ℝ) ≤ (s n : ℝ) - 2 ∧ (s n : ℝ) - 2 ≤ 1 ↔
          (1 : ℝ) ≤ s n ∧ (s n : ℝ) ≤ 3 := by
        constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
      exact this.trans (by norm_cast)
    _ = _ := by decide +kernel

-- The negative-centered interval [-2,0] meets the range at zero. Only
-- input 1 contributes because the count ranges over positive inputs.
example : (Ioc 0 12).filter (fun n => |(s n : ℝ) - (-1)| ≤ 1) = {1} := by
  calc
    _ = (Ioc 0 12).filter (fun n => s n = 0) := by
      apply filter_congr
      intro n _
      rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]
      simp
    _ = _ := by decide +kernel

example (t w : ℝ) : (Ioc 0 0).filter (fun n => |(s n : ℝ) - t| ≤ w) = ∅ := by simp

-- This radius exceeds the square root for X > 1.
example (t : ℕ → ℝ) :
    Tendsto (fun X : ℕ => (((Ioc 0 X).filter fun n =>
      |(s n : ℝ) - t X| ≤ (X : ℝ) ^ (3 / 4 : ℝ)).card : ℝ) / X) atTop (𝓝 0) := by
  apply tendsto_card_aliquot_output_window_div
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  change (X : ℝ) ^ (-(1 / 4 : ℝ)) = (X : ℝ) ^ (3 / 4 : ℝ) / X
  rw [← Real.rpow_sub_one (Nat.cast_ne_zero.mpr hX.ne')]
  norm_num

#print axioms card_periodic_slope_window_le
#print axioms card_aliquot_output_window_le
#print axioms exists_radius_card_aliquot_output_window_lt
#print axioms tendsto_card_aliquot_output_window_div

end CheckOutputIntervals
