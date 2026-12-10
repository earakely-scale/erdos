import ErdosSwarm.Erdos530Gap93.Data
import ErdosSwarm.Erdos530Gap.RefinementPath
import ErdosSwarm.Erdos530Gap103.Recorded

/-!
# The outer cover for the 93/100 row of Erdős #530

Brief C2 of `PLAN.md`, with the statement of `Plan.lean`. Each sample container `C` of
K1 (size at most `193 m`) is refined by the accepted five-rule run at level
`L₁ = firstLevel`. C1 (`FirstLeafSize`) makes the leaf output `F ∪ U` of every large
Sidon target narrower than `A m`. The outer family is the union, over the sample
containers, of these narrow outputs. Gap103's `leaf_count_of_level` at density
`ρ = 18/L₁` (its hypothesis `18 ≤ ρ L₁` holds with equality) bounds the leaves of one
container by `exp (ρ |C| (1 - log ρ)) ≤ exp (f₁ m (1 + log (L₁/18)))`, where
`f₁ = 18·193/L₁`. The proof follows Gap94's `OuterCover.lean`.
Source: `experiments/erdos530/upper-slope2/NOTES.md` §5.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (leaves)
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

noncomputable section

/-- At level `L₁`, a container of size at most `193 m` has at most
`exp (f₁ m (1 + log (L₁/18)))` leaves. -/
theorem first_leaf_count {M : ℕ} {C : Finset ℕ} (hC : (C.card : ℝ) ≤ 193 * m M) :
    ((leaves C firstLevel).card : ℝ) ≤
      Real.exp (firstFrac * m M * (1 + Real.log (firstLevel / 18))) := by
  have hL : (18 : ℝ) ≤ firstLevel := by norm_num [firstLevel]
  have hL0 : (0 : ℝ) < firstLevel := by linarith
  have hr : (0 : ℝ) < 18 / firstLevel := by positivity
  have hr1 : (18 : ℝ) / firstLevel ≤ 1 := (div_le_one hL0).mpr hL
  have h18 : (18 : ℝ) ≤ 18 / firstLevel * firstLevel := by rw [div_mul_cancel₀ _ hL0.ne']
  refine (Erdos530Gap103.leaf_count_of_level C (by norm_num [firstLevel]) hr hr1 h18).trans ?_
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (18 / firstLevel) = -Real.log ((firstLevel : ℝ) / 18) := by
    rw [← Real.log_inv, inv_div]
  have hlog0 : 0 ≤ Real.log ((firstLevel : ℝ) / 18) :=
    Real.log_nonneg ((one_le_div (by norm_num)).mpr hL)
  have hcard : 18 / (firstLevel : ℝ) * C.card ≤ firstFrac * m M :=
    calc 18 / (firstLevel : ℝ) * C.card ≤ 18 / firstLevel * (193 * m M) :=
          mul_le_mul_of_nonneg_left hC hr.le
      _ = firstFrac * m M := by rw [firstFrac]; ring
  rw [hlog, sub_neg_eq_add]
  exact mul_le_mul_of_nonneg_right hcard (by linarith)

/-- C2. Union of the narrow first-refinement outputs over the sample containers. The
hypothesis `_hs` is the statement of K1 `sample_cover` in `Plan.lean`. -/
theorem outer_cover_of_parts
    (_hs : ∀ {M : ℕ} (_hm : LargeHost M), Cover M (target M) (193 * m M) (sampleCost M))
    (_hf : FirstLeafSize) : OuterCover := by
  intro M hm
  obtain ⟨F, hFcard, hFsub, hFcov⟩ := _hs hm
  set X := firstFrac * m M * (1 + Real.log ((firstLevel : ℝ) / 18)) with hX
  let out : Finset ℕ → Finset (Finset ℕ) := fun C =>
    (leaves C firstLevel).image fun P => P.fixed ∪ P.live
  let family := (F.biUnion out).filter fun D => D ⊆ host M ∧ (D.card : ℝ) ≤ capA * m M
  refine ⟨family, ?_, fun D hD => (mem_filter.mp hD).2, ?_⟩
  · have hleaf : ∀ C ∈ F, ((out C).card : ℝ) ≤ Real.exp X := fun C hC =>
      (Nat.cast_le.mpr card_image_le).trans (first_leaf_count (hFsub C hC).2)
    calc (family.card : ℝ) ≤ (F.biUnion out).card := by exact_mod_cast card_filter_le _ _
      _ ≤ ∑ C ∈ F, ((out C).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _C ∈ F, Real.exp X := sum_le_sum hleaf
      _ = F.card * Real.exp X := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (sampleCost M) * Real.exp X :=
        mul_le_mul_of_nonneg_right hFcard (Real.exp_pos _).le
      _ = Real.exp (sampleCost M + X) := by rw [← Real.exp_add]
  · intro I hI hs hk
    obtain ⟨C, hC, hIC⟩ := hFcov I hI hs hk
    obtain ⟨hCh, hCcap⟩ := hFsub C hC
    obtain ⟨_, _, hfol, hin, _, _⟩ :=
      refinement_path C I firstLevel (by norm_num [firstLevel]) hIC hs
    have hlt := _hf hm hCh hCcap hIC hs hk
    refine ⟨_, mem_filter.mpr ⟨mem_biUnion.mpr ⟨C, hC, mem_image.mpr
      ⟨_, mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hIC, hs⟩, rfl⟩, rfl⟩⟩,
      hin.trans hCh, hlt.le⟩, hfol.1⟩

end

end ErdosSwarm.Erdos530Gap93
