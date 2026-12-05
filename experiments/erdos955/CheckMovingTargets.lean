import ErdosSwarm

/-! Root-import checks for moving targets and heavy aliquot fibres in Erdős problem 955. -/

namespace CheckMovingTargets

open Finset Filter ErdosSwarm.Erdos955
open _root_.Erdos955 (s)
open scoped Topology

example {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 2 ∧ ∀ᶠ X : ℕ in atTop, ∀ B : Finset ℕ,
      (B.card : ℝ) ≤ (X : ℝ) ^ (1 / 2 + κ) →
        (((Ioc 0 X).filter fun n => s n ∈ B).card : ℝ) ≤ η * X :=
  exists_exponent_card_aliquot_preimage_le hη

example (B : ℕ → Finset ℕ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hB : ∀ᶠ X : ℕ in atTop, ((B X).card : ℝ) ≤ (X : ℝ) ^ (1 / 2 + ε X)) :
    Tendsto (fun X : ℕ => (((Ioc 0 X).filter fun n => s n ∈ B X).card : ℝ) / X)
      atTop (𝓝 0) :=
  tendsto_card_aliquot_preimage_div B hε hB

open scoped Classical in
example {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 2 ∧ ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun n => (X : ℝ) ^ (1 / 2 - κ) <
        (((Ioc 0 X).filter fun m => s m = s n).card : ℝ)).card : ℝ) ≤ η * X :=
  exists_exponent_card_heavy_aliquot_inputs_le hη

example (X : ℕ) : (Ioc 0 X).filter (fun n => s n ∈ (∅ : Finset ℕ)) = ∅ := by simp

private def targets (X : ℕ) : Finset ℕ := {X - 19, X ^ 2 + 1}

example : Tendsto (fun X : ℕ => (((Ioc 0 X).filter fun n => s n ∈ targets X).card : ℝ) / X)
    atTop (𝓝 0) := by
  apply tendsto_card_aliquot_preimage_div targets (ε := fun _ => 0) tendsto_const_nhds
  have hgrowth := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hgrowth] with X hX
  have hcard : (targets X).card ≤ 2 := card_le_two
  exact (by exact_mod_cast hcard : ((targets X).card : ℝ) ≤ 2).trans (by simpa using hX)

example : (Ioc 0 24).filter (fun n => s n ∈ targets 24) = ∅ ∧
    (Ioc 0 25).filter (fun n => s n ∈ targets 25) = {6, 25} := by
  decide +kernel

-- The single heavy output accounts for all nine inputs in its fibre.
example : ((Ioc 0 25).image s).filter (fun a => 2 < aliquotFiberCard 25 a) = {1} ∧
    (Ioc 0 25).filter (fun n => 2 < aliquotFiberCard 25 (s n)) =
      {2, 3, 5, 7, 11, 13, 17, 19, 23} ∧
    ((Ioc 0 25).filter fun n => 2 < aliquotFiberCard 25 (s n)).card = 9 := by
  decide +kernel

#print axioms exists_exponent_card_aliquot_preimage_le
#print axioms tendsto_card_aliquot_preimage_div
#print axioms exists_exponent_card_heavy_aliquot_inputs_le

end CheckMovingTargets
