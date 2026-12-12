import ErdosSwarm.Erdos652Elekes
import ErdosSwarm.Erdos652First

/-!
# Monotonicity of the distance coefficients in Erdős #652

A configuration with at least `k + 1` points below the distance threshold also witnesses
admissibility at `k`. The sets of admissible constants therefore shrink with `k`, and their
infima increase. Thus divergence to infinity is equivalent to reaching every real threshold.
At `k = 1`, the centre of the circle construction determines just one distance, so every
positive constant is admissible and the infimum is zero.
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

theorem admissibleConstant_one_iff {a : ℝ} : AdmissibleConstant 1 a ↔ 0 < a := by
  refine ⟨fun h => h.1, fun ha => ⟨ha, ?_⟩⟩
  have hlim : Tendsto (fun n : ℕ => a * Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha
  filter_upwards [eventually_ge_atTop 2, hlim.eventually_gt_atTop 1] with n hn hbound
  obtain ⟨points, hcard, point, hpoint, hdist⟩ := first n hn
  refine ⟨points, hcard, Finset.card_pos.mpr ⟨point, Finset.mem_filter.mpr ⟨hpoint, ?_⟩⟩⟩
  simpa only [hdist, Nat.cast_one] using hbound

theorem alpha_one : alpha 1 = 0 := by
  have hset : {a | AdmissibleConstant 1 a} = Set.Ioi 0 :=
    Set.ext fun _ => admissibleConstant_one_iff
  rw [alpha, hset, csInf_Ioi]

theorem erdos_652_iff :
    (type_of% @_root_.Erdos652.erdos_652) ↔ ∀ C : ℝ, ∃ k, C ≤ alpha k :=
  ⟨fun h C => (h.eventually_ge_atTop C).exists, tendsto_atTop_atTop_of_monotone alpha_mono⟩

end ErdosSwarm.Erdos652.AlphaMono
