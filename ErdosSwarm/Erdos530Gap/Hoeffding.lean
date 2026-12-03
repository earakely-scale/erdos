import ErdosSwarm.Erdos530Gap.Data
import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration for independent deletions in Erdős #530

On the common deletion space, the number of deleted points in a fixed subset is
a sum of independent zero-one variables. The centered sum has sub-Gaussian
parameter `B.card / 4`. Section 3 of
`experiments/erdos530/upper-canonical-deletion/NOTES.md` uses the Chernoff
bound at `2 * s` for this sum and its negative.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

private def bit (b : Bool) : ℝ := if b then 1 else 0

private theorem centered_bit_subgaussian (p : unitInterval) :
    HasSubgaussianMGF (fun b => bit b - (p : ℝ)) (1 / 4) (bernoulliMeasure true false p) := by
  have hmean : ∫ b, bit b ∂bernoulliMeasure true false p = (p : ℝ) := by
    simp [integral_bernoulliMeasure, bit]
  have hrange : ∀ᵐ b ∂bernoulliMeasure true false p, bit b ∈ Set.Icc 0 1 :=
    ae_of_all _ fun b => by cases b <;> simp [bit]
  have h := hasSubgaussianMGF_of_mem_Icc (Measurable.of_discrete (f := bit)).aemeasurable hrange
  norm_num [hmean] at h ⊢
  exact h

private theorem centered_count_subgaussian {Ω B : Finset ℕ} (hB : B ⊆ Ω) (p : unitInterval) :
    HasSubgaussianMGF (fun ω => ((deleted Ω ω ∩ B).card : ℝ) - (p : ℝ) * B.card)
      ((B.card : ℝ≥0) / 4) (deletionLaw Ω p) := by
  classical
  let T := B.subtype (· ∈ Ω)
  let val : Ω ↪ ℕ := Function.Embedding.subtype (· ∈ Ω)
  have hT : T.map val = B := subtype_map_of_mem fun _ hi => hB hi
  have hcard : T.card = B.card := by simpa only [card_map] using congrArg Finset.card hT
  have hcount (ω : Mask Ω) : ∑ i ∈ T, bit (ω i) = ((deleted Ω ω ∩ B).card : ℝ) := by
    change _ = ((((Ω.attach.filter fun i => ω i = true).map val) ∩ B).card : ℝ)
    rw [← hT, ← map_inter, card_map, filter_inter,
      inter_eq_right.mpr (show T ⊆ Ω.attach from fun i _ => mem_attach _ i)]
    exact sum_boole _ _
  let Y (i : Ω) (ω : Mask Ω) := bit (ω i) - (p : ℝ)
  have hind : iIndepFun Y (deletionLaw Ω p) :=
    iIndepFun_pi (X := fun _ : Ω => fun b : Bool => bit b - (p : ℝ))
      (μ := fun _ : Ω => bernoulliMeasure true false p)
      (fun _ => Measurable.of_discrete.aemeasurable)
  have hcoord (i : Ω) : HasSubgaussianMGF (Y i) (1 / 4) (deletionLaw Ω p) := by
    have heval := measurePreserving_eval (fun _ : Ω => bernoulliMeasure true false p) i
    apply HasSubgaussianMGF.of_map (X := fun b : Bool => bit b - (p : ℝ))
      heval.measurable.aemeasurable
    rw [deletionLaw, heval.map_eq]
    exact centered_bit_subgaussian p
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind (s := T) (c := fun _ => 1 / 4)
    (fun i _ => hcoord i)
  have hparam : (∑ _i ∈ T, (1 / 4 : ℝ≥0)) = B.card / 4 := by
    simp [hcard, div_eq_mul_inv]
  rw [hparam] at hsum
  apply hsum.congr
  exact ae_of_all _ fun ω => by simp [Y, sum_sub_distrib, hcount, hcard, mul_comm]

/-- Both tails of the deletion count on `B`, measured on the full host `Ω`. -/
theorem bernoulli_card_hoeffding {Ω B : Finset ℕ} (hB : B ⊆ Ω) (p : unitInterval)
    {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (hn : (B.card : ℝ) ≤ 2 * m) :
    let μ := deletionLaw Ω p
    let X := fun ω => ((deleted Ω ω ∩ B).card : ℝ)
    μ.real {ω | X ω + s * m ≤ (p : ℝ) * B.card} ≤ Real.exp (-(s ^ 2) * m) ∧
    μ.real {ω | (p : ℝ) * B.card + s * m ≤ X ω} ≤ Real.exp (-(s ^ 2) * m) := by
  let Y (ω : Mask Ω) := ((deleted Ω ω ∩ B).card : ℝ) - (p : ℝ) * B.card
  let c : ℝ≥0 := ⟨m / 2, (half_pos hm).le⟩
  have hY : HasSubgaussianMGF Y c (deletionLaw Ω p) := by
    have h := centered_count_subgaussian hB p
    refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
    gcongr
    change (((B.card : ℝ≥0) / 4 : ℝ≥0) : ℝ) ≤ m / 2
    push_cast
    linarith
  have rate : -(s * m) ^ 2 / (2 * (c : ℝ)) = -(s ^ 2) * m := by
    change -(s * m) ^ 2 / (2 * (m / 2)) = -(s ^ 2) * m
    rw [mul_div_cancel₀ m two_ne_zero, div_eq_iff hm.ne']
    ring
  have hsm := (mul_pos hs hm).le
  constructor
  · simpa only [Pi.neg_apply, Y, neg_sub, le_sub_iff_add_le', rate] using hY.neg.measure_ge_le hsm
  · simpa only [Y, le_sub_iff_add_le', rate] using hY.measure_ge_le hsm

end ErdosSwarm.Erdos530Gap
