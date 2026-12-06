import ErdosSwarm

/-! Root-import checks for small aliquot outputs at a moving cutoff. -/

namespace CheckSmallOutputs

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Topology

example {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) : n ≤ p * s n :=
  le_prime_mul_s_of_dvd hp hpn

open scoped Classical in
example (X Y L K : ℕ) :
    ((Ioc 0 X).filter fun n => s n ≤ Y).card ≤ L * Y +
      ((Ioc 0 X).filter fun n => ¬GoodFactorizationInput L K n).card :=
  card_small_aliquot_outputs_le X Y L K

example {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n => D * s n ≤ X ∨ D * X < s n).card : ℝ) ≤ η * X :=
  exists_multiplier_card_aliquot_outside_le hη

example (Y : ℕ → ℕ) (hY : Tendsto (fun X : ℕ => (Y X : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (((Ioc 0 X).filter fun n => s n ≤ Y X).card : ℝ) / X)
      atTop (𝓝 0) :=
  tendsto_card_small_aliquot_outputs_div Y hY

example : 7 = 7 * s 7 ∧ 21 ≤ 3 * s 21 ∧ s 21 = 11 := by decide +kernel

example : (Ioc 0 0).filter (fun n => s n ≤ 0) = ∅ ∧
    (Ioc 0 12).filter (fun n => s n ≤ 0) = {1} := by decide +kernel

-- At D=2 the lower equality at X=12 is included. The upper equality at X=183
-- is excluded, although the same input exceeds the upper bound at X=182.
private def outside (X D : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n => D * s n ≤ X ∨ D * X < s n

example : 6 ∉ outside 11 2 ∧ 6 ∈ outside 12 2 ∧
    outside 12 2 = {1, 2, 3, 4, 5, 6, 7, 9, 11} := by decide +kernel

example : s 180 = 366 ∧ 180 ∈ outside 182 2 ∧ 180 ∉ outside 183 2 := by
  simp only [outside, mem_filter, mem_Ioc]
  decide +kernel

-- On even indices the cutoff grows faster than the square root. It returns
-- to zero at every odd index.
private noncomputable def cutoff (X : ℕ) : ℕ :=
  if Even X then ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ else 0

example : Tendsto (fun X : ℕ => (((Ioc 0 X).filter fun n => s n ≤ cutoff X).card : ℝ) / X)
    atTop (𝓝 0) := by
  apply tendsto_card_small_aliquot_outputs_div
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.squeeze' hlim (.of_forall fun X => by positivity) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hle : (cutoff X : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    unfold cutoff
    split
    · exact Nat.floor_le (by positivity)
    · simp only [Nat.cast_zero]
      positivity
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  calc
    _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) / X := div_le_div_of_nonneg_right hle hx.le
    _ = (X : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_sub_one hx.ne']
      norm_num

#print axioms le_prime_mul_s_of_dvd
#print axioms card_small_aliquot_outputs_le
#print axioms exists_multiplier_card_aliquot_outside_le
#print axioms tendsto_card_small_aliquot_outputs_div

end CheckSmallOutputs
