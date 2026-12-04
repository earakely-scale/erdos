import ErdosSwarm.Erdos530Gap78.Data
import ErdosSwarm.Erdos530Gap103.Recorded

/-!
# Refinement at level `⌈m^(5/32)⌉` for Erdős #530

Equation (6) of Theorem 5 in `experiments/erdos530/upper-deletion-constant/NOTES.md`
bounds the number of leaves in one container and the size of each recorded set.
We count the leaves by replaying the recorded sets as in `Erdos530Gap103/Recorded.lean`.
The initial one-step containers come from
[Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.Refinement

/-- At this level, the weight `ρ = 24 / m^(5/32)` pays for the recorded vertices
and satisfies `ρ |C| ≤ 48 m^(27/32)`. -/
private theorem refinement_weight_bounds {m : ℝ} {C : Finset ℕ} (hm : (2 : ℝ) ^ 256 ≤ m)
    (hn : (C.card : ℝ) ≤ 2 * m) :
    let ρ := 24 / m ^ (5 / 32 : ℝ)
    3 ≤ level532 m ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 18 ≤ ρ * level532 m ∧
      ρ * C.card ≤ 48 * m ^ (27 / 32 : ℝ) := by
  let u := m ^ (5 / 32 : ℝ)
  let ρ := 24 / u
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hu₀ : 0 < u := Real.rpow_pos_of_pos hm₀ _
  have hu24 : 24 ≤ u := calc
    24 ≤ ((2 : ℝ) ^ (256 : ℕ)) ^ (5 / 32 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ ≤ u := Real.rpow_le_rpow (by positivity) hm (by norm_num)
  have huL : u ≤ (level532 m : ℝ) := Nat.le_ceil _
  have hl : 3 ≤ level532 m := by exact_mod_cast (show (3 : ℝ) ≤ level532 m by linarith)
  have hρ : 0 < ρ := div_pos (by norm_num) hu₀
  refine ⟨hl, hρ, (div_le_one hu₀).mpr hu24, ?_, ?_⟩
  · calc (18 : ℝ) ≤ 24 := by norm_num
         _ = ρ * u := (div_mul_cancel₀ _ hu₀.ne').symm
         _ ≤ ρ * level532 m := mul_le_mul_of_nonneg_left huL hρ.le
  · have hscale : m / u = m ^ (27 / 32 : ℝ) := by
      apply (div_eq_iff hu₀.ne').mpr
      dsimp only [u]
      rw [← Real.rpow_add hm₀]
      norm_num
    calc ρ * C.card ≤ ρ * (2 * m) := mul_le_mul_of_nonneg_left hn hρ.le
         _ = 48 * (m / u) := by dsimp only [ρ]; ring
         _ = _ := by rw [hscale]

/-- The number of terminal leaves in a container at level `⌈m^(5/32)⌉` satisfies (6). -/
theorem refined_count {M : ℕ} {C : Finset ℕ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M)
    (hn : (C.card : ℝ) ≤ 2 * Real.sqrt M) :
    ((Erdos530Gap103.leaves C (level532 (Real.sqrt M))).card : ℝ) ≤
      Real.exp (refinedLog (Real.sqrt M)) := by
  set m := Real.sqrt M
  let ρ := 24 / m ^ (5 / 32 : ℝ)
  obtain ⟨hl, hρ, hρ₁, hρl, hsize⟩ := refinement_weight_bounds hm hn
  refine (Erdos530Gap103.leaf_count_of_level C hl hρ hρ₁ hρl).trans (Real.exp_le_exp.mpr ?_)
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hlog : Real.log ρ = Real.log 24 - (5 / 32) * Real.log m := by
    rw [show ρ = 24 / m ^ (5 / 32 : ℝ) from rfl,
        Real.log_div (by norm_num) (Real.rpow_pos_of_pos hm₀ _).ne', Real.log_rpow hm₀]
  calc
    ρ * C.card * (1 - Real.log ρ) ≤ 48 * m ^ (27 / 32 : ℝ) * (1 - Real.log ρ) :=
      mul_le_mul_of_nonneg_right hsize (by linarith [Real.log_nonpos hρ.le hρ₁])
    _ ≤ refinedLog m := by
      rw [refinedLog, mul_right_comm, mul_right_comm (24 : ℝ)]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hm₀.le _)
      rw [hlog]
      linarith only [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 24 by norm_num)]

/-- Every Sidon subset follows a leaf whose recorded and live vertices are disjoint
and lie in the container. Its recorded set has at most `64 m^(27/32)` vertices. -/
theorem refined_leaf {M : ℕ} {C I : Finset ℕ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M)
    (hn : (C.card : ℝ) ≤ 2 * Real.sqrt M) (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    let L := (follow C (level532 (Real.sqrt M)) I).1.leaf
    L ∈ Erdos530Gap103.leaves C (level532 (Real.sqrt M)) ∧ L.follows I ∧
      L.fixed ∪ L.live ⊆ C ∧ Disjoint L.fixed L.live ∧
      (L.fixed.card : ℝ) ≤ 64 * Real.sqrt M ^ (27 / 32 : ℝ) := by
  classical
  set m := Real.sqrt M
  obtain ⟨hl, _, _, hρl, hsize⟩ := refinement_weight_bounds hm hn
  obtain ⟨_, _, hfollows, hinside, hdisj, _⟩ := refinement_path C I (level532 m) hl hI hsid
  refine ⟨mem_image.mpr ⟨I, mem_filter.mpr ⟨mem_powerset.mpr hI, hsid⟩, rfl⟩,
    hfollows, hinside, hdisj, ?_⟩
  exact ((Erdos530Gap103.fixed_card_le_of_level hl hρl hI hsid).trans hsize).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (48 : ℝ) ≤ 64) (by positivity))

end ErdosSwarm.Erdos530Gap78
