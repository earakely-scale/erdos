import ErdosSwarm.Erdos530Gap96.Data
import ErdosSwarm.Erdos530Gap103.Recorded
import ErdosSwarm.Erdos530Gap78.Assembly
import ErdosSwarm.Erdos530Gap78.GraphSize

/-!
# Refinement at level `2^46` for the 24/25 bound in Erdős #530

The initial containers come from the fingerprint construction of Phal and Gemini, §4.
For a container of size at most `401m`, with `m = √M`, the fixed level in
`Erdos530Gap96/PLAN.md` gives the record and leaf-count bounds of
`experiments/erdos530/upper-deletion-sharper/NOTES.md` §§2 and 5. The interval estimate
applied to a maximum independent set gives the stated bound for the terminal graph.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap103 (leaves fixed_card_le_of_level leaf_count_of_level edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap78 (exists_indep_card_eq additiveQuadruples_subset_edgeFree)

local notation "ρ" => (18 / 2 ^ 46 : ℝ)

private theorem record_weight_card_le {M : ℕ} {C : Finset ℕ}
    (hn : (C.card : ℝ) ≤ width * Real.sqrt M) :
    ρ * C.card ≤ recFrac * Real.sqrt M := by
  rw [recFrac, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

/-- The leaf followed by a Sidon set records at most `recFrac · √M` vertices. -/
theorem leaf96 {M : ℕ} {C I : Finset ℕ} (hn : (C.card : ℝ) ≤ width * Real.sqrt M)
    (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    let L := (follow C level96 I).1.leaf
    L ∈ leaves C level96 ∧ L.follows I ∧ L.fixed ∪ L.live ⊆ C ∧ Disjoint L.fixed L.live ∧
      (L.fixed.card : ℝ) ≤ recFrac * Real.sqrt M := by
  classical
  have hl : 3 ≤ level96 := by norm_num [level96]
  have hρl : 18 ≤ ρ * level96 := by norm_num [level96]
  obtain ⟨_, _, hfollows, hinside, hdisj, _⟩ := refinement_path C I level96 hl hI hsid
  refine ⟨mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hI, hsid⟩, rfl⟩,
    hfollows, hinside, hdisj, ?_⟩
  exact (fixed_card_le_of_level hl hρl hI hsid).trans (record_weight_card_le hn)

/-- The number of leaves of one container is at most `exp (refineRate · √M)`. -/
theorem leaf_count96 {M : ℕ} {C : Finset ℕ} (hn : (C.card : ℝ) ≤ width * Real.sqrt M) :
    ((leaves C level96).card : ℝ) ≤ Real.exp (refineRate * Real.sqrt M) := by
  have hρ : 0 < ρ := by norm_num
  have hρ₁ : ρ ≤ 1 := by norm_num
  refine (leaf_count_of_level C (l := level96) (by norm_num [level96]) hρ hρ₁
    (by norm_num [level96])).trans (Real.exp_le_exp.mpr ?_)
  calc
    ρ * C.card * (1 - Real.log ρ) ≤ recFrac * Real.sqrt M * (1 - Real.log ρ) :=
      mul_le_mul_of_nonneg_right (record_weight_card_le hn)
        (sub_nonneg.mpr ((Real.log_nonpos hρ.le hρ₁).trans zero_le_one))
    _ = refineRate * Real.sqrt M := mul_right_comm _ _ _

set_option exponentiation.threshold 1024 in
/-- The census bounds the additive quadruples of a maximum independent set.
At `√M ≥ 2^512` their contribution fits the interval estimate. -/
theorem indepNum_le_96 {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2)) :
    ((G.induce (U : Set ℕ)).indepNum : ℝ) ≤
      (1 + 52 * Real.sqrt M ^ (-(1 / 8 : ℝ))) * Real.sqrt M := by
  obtain ⟨J, hJU, hind, hcard⟩ := exists_indep_card_eq G U
  rw [← hcard]
  apply card_le_of_few_additiveQuadruples (hJU.trans hU)
  set m := Real.sqrt (M : ℝ)
  have hm₀ : 0 ≤ m := Real.sqrt_nonneg _
  have hJ : (J.card : ℝ) ≤ width * m := (Nat.cast_le.mpr (card_le_card hJU)).trans hn
  have hQ : ((additiveQuadruples J).card : ℝ) ≤ (edgeFreeQuadruples G U).card :=
    Nat.cast_le.mpr (card_le_card (additiveQuadruples_subset_edgeFree G hJU hind))
  have hscale : width * (1 + ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2)) ≤
      50 * m ^ (3 / 4 : ℝ) := calc
    _ ≤ 50 * ((2 : ℝ) ^ (512 : ℕ)) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [width, level96]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm (by norm_num))
      (by norm_num)
  calc
    _ ≤ (width * (1 + ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2))) * m := by
      linarith only [hJ, hQ, hquads, Nat.cast_nonneg (α := ℝ) (edgeFreeQuadruples G U).card]
    _ ≤ (50 * m ^ (3 / 4 : ℝ)) * m := mul_le_mul_of_nonneg_right hscale hm₀
    _ = 50 * m ^ (7 / 4 : ℝ) := by
      rw [mul_assoc, show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num,
        Real.rpow_add_one' hm₀ (by norm_num)]

end ErdosSwarm.Erdos530Gap96
