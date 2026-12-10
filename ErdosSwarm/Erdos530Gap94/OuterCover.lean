import ErdosSwarm.Erdos530Gap.RefinementPath
import ErdosSwarm.Erdos530Gap103.Recorded
import ErdosSwarm.Erdos530Gap94.Data

/-!
# The outer cover for the 47/50 bound in Erdős #530

Brief C2 of `PLAN.md`. Each first container `C` (cap `6 w^18`) is refined by the
accepted five-rule run at level `firstLevel M = ⌈3 w^4 / 2⌉`. Brief C1
(`OuterLeafSize`) makes the leaf output `F ∪ U` of every large Sidon target
narrower than `4 m`. The outer family is the union, over the first containers, of
these narrow outputs. At density `r = 12 / w^4` the accepted leaf count gives
`log #leaves ≤ r |C| (1 - log r) ≤ 72 w^14 (1 + log m / 4)`, and `72 w^14 = 72 m / w^2`,
which is the second summand of `outerCost`.
Source: `experiments/erdos530/upper-slope/NOTES.md` §1.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (leaves)
open scoped Classical

noncomputable section

def OuterLeafSize : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ {C I : Finset ℕ}, C ⊆ host M → (C.card : ℝ) ≤ 6 * w M ^ 18 →
    I ⊆ C → IsSidon (I : Set ℕ) → outerSize M ≤ I.card →
    let P := (follow C (firstLevel M) I).1.leaf
    ((P.fixed ∪ P.live).card : ℝ) < 4 * m M

def OuterCover : Prop :=
  ∀ {M : ℕ}, LargeHost M → Cover M (outerSize M) (4 * m M) (outerCost M)

/-- At the first level, a container of size at most `6 w^18` has at most
`exp (72 m / w^2 * (1 + log m / 4))` leaves. -/
theorem first_leaf_count {M : ℕ} (hm : LargeHost M) {C : Finset ℕ}
    (hC : (C.card : ℝ) ≤ 6 * w M ^ 18) :
    3 ≤ firstLevel M ∧ ((leaves C (firstLevel M)).card : ℝ) ≤
      Real.exp ((72 * m M / w M ^ 2) * (1 + Real.log (m M) / 4)) := by
  obtain ⟨hw, hw16⟩ := scale_facts hm
  have hw0 : 0 < w M := lt_of_lt_of_le (by norm_num) hw
  have hu0 : 0 < w M ^ 4 := by positivity
  have hu : (12 : ℝ) ≤ w M ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hw 4)
  have hceil : 3 * w M ^ 4 / 2 ≤ (firstLevel M : ℝ) := Nat.le_ceil _
  have hl : 3 ≤ firstLevel M := by
    exact_mod_cast (show (3 : ℝ) ≤ firstLevel M by linarith)
  have hr : 0 < 12 / w M ^ 4 := by positivity
  have hr1 : 12 / w M ^ 4 ≤ 1 := (div_le_one hu0).mpr hu
  have h18 : 18 ≤ (12 / w M ^ 4) * firstLevel M := by
    calc (18 : ℝ) = (12 / w M ^ 4) * (3 * w M ^ 4 / 2) := by field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hceil hr.le
  refine ⟨hl, (Erdos530Gap103.leaf_count_of_level C hl hr hr1 h18).trans ?_⟩
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (12 / w M ^ 4) ≤ 0 := Real.log_nonpos hr.le hr1
  have e1 : Real.log (12 / w M ^ 4) = Real.log 12 - 4 * Real.log (w M) := by
    rw [Real.log_div (by norm_num) hu0.ne', Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (m M) = 16 * Real.log (w M) := by
    rw [← hw16, Real.log_pow]
    push_cast
    ring
  have e3 : 72 * m M / w M ^ 2 = (12 / w M ^ 4) * (6 * w M ^ 18) := by
    rw [← hw16]
    field_simp
    ring
  have hlog12 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  rw [e3, e2]
  calc (12 / w M ^ 4) * C.card * (1 - Real.log (12 / w M ^ 4))
      ≤ (12 / w M ^ 4) * (6 * w M ^ 18) * (1 - Real.log (12 / w M ^ 4)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hr.le) (by linarith)
    _ ≤ (12 / w M ^ 4) * (6 * w M ^ 18) * (1 + 16 * Real.log (w M) / 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [e1]
        linarith

/-- C2. Take the union of the narrow leaf outputs over the first containers. -/
theorem outer_cover_of_parts
    (_hfirst : ∀ {M : ℕ}, LargeHost M → Cover M (outerSize M) (6 * w M ^ 18) (firstCost M))
    (_hsize : OuterLeafSize) : OuterCover := by
  intro M hm
  obtain ⟨F, hFcard, hFsub, hFcov⟩ := _hfirst hm
  set X := (72 * m M / w M ^ 2) * (1 + Real.log (m M) / 4) with hX
  let out : Finset ℕ → Finset (Finset ℕ) := fun C =>
    (leaves C (firstLevel M)).image fun P => P.fixed ∪ P.live
  let family := (F.biUnion out).filter fun D => D ⊆ host M ∧ (D.card : ℝ) ≤ 4 * m M
  refine ⟨family, ?_, fun D hD => (mem_filter.mp hD).2, ?_⟩
  · have hleaf : ∀ C ∈ F, ((out C).card : ℝ) ≤ Real.exp X := fun C hC =>
      (Nat.cast_le.mpr card_image_le).trans (first_leaf_count hm (hFsub C hC).2).2
    calc (family.card : ℝ) ≤ (F.biUnion out).card := by exact_mod_cast card_filter_le _ _
      _ ≤ ∑ C ∈ F, ((out C).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _C ∈ F, Real.exp X := sum_le_sum hleaf
      _ = F.card * Real.exp X := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (firstCost M) * Real.exp X :=
        mul_le_mul_of_nonneg_right hFcard (Real.exp_pos _).le
      _ = Real.exp (outerCost M) := by rw [← Real.exp_add, hX, outerCost]
  · intro I hI hs hk
    obtain ⟨C, hC, hIC⟩ := hFcov I hI hs hk
    obtain ⟨hCh, hCcap⟩ := hFsub C hC
    obtain ⟨_, _, hfol, hin, _, _⟩ :=
      refinement_path C I (firstLevel M) (first_leaf_count hm hCcap).1 hIC hs
    have hlt := _hsize hm hCh hCcap hIC hs hk
    refine ⟨_, mem_filter.mpr ⟨mem_biUnion.mpr ⟨C, hC, mem_image.mpr
      ⟨_, mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hIC, hs⟩, rfl⟩, rfl⟩⟩,
      hin.trans hCh, hlt.le⟩, hfol.1⟩

end

end ErdosSwarm.Erdos530Gap94
