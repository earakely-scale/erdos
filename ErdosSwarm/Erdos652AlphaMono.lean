import ErdosSwarm.Erdos652Elekes

/-!
# Monotonicity of the distance coefficients in Erdős #652

A configuration with at least `k + 1` points below the distance threshold also witnesses
admissibility at `k`. The sets of admissible constants therefore shrink with `k`, and their
infima increase. Thus divergence to infinity is equivalent to reaching every real threshold.
-/

open Erdos652 Filter

namespace ErdosSwarm.Erdos652.AlphaMono

theorem admissibleConstant_of_succ {k : ℕ} {a : ℝ} (ha : AdmissibleConstant (k + 1) a) :
    AdmissibleConstant k a := by
  refine ⟨ha.1, ?_⟩
  filter_upwards [ha.2] with n hn
  obtain ⟨points, hcard, hcount⟩ := hn
  exact ⟨points, hcard, (Nat.le_succ k).trans hcount⟩

theorem alpha_nonneg (k : ℕ) : 0 ≤ alpha k :=
  le_csInf ⟨_, admissibleConstant k⟩ fun _ ha => ha.1.le

theorem alpha_mono : Monotone alpha := by
  apply monotone_nat_of_le_succ
  intro k
  exact csInf_le_csInf ⟨0, fun _ ha => ha.1.le⟩ ⟨_, admissibleConstant (k + 1)⟩
    fun _ ha => admissibleConstant_of_succ ha

theorem alpha_zero : alpha 0 = 0 := by
  classical
  have hset : {a | AdmissibleConstant 0 a} = Set.Ioi 0 := by
    ext a
    constructor
    · intro ha
      exact ha.1
    · intro ha
      refine ⟨ha, Eventually.of_forall fun n => ?_⟩
      refine ⟨(Finset.range n).image centre, ?_, Nat.zero_le _⟩
      rw [Finset.card_image_of_injective _ centre_injective, Finset.card_range]
  rw [alpha, hset, csInf_Ioi]

theorem erdos_652_iff :
    (type_of% @_root_.Erdos652.erdos_652) ↔ ∀ C : ℝ, ∃ k, C ≤ alpha k :=
  ⟨fun h C => (h.eventually_ge_atTop C).exists, tendsto_atTop_atTop_of_monotone alpha_mono⟩

end ErdosSwarm.Erdos652.AlphaMono
