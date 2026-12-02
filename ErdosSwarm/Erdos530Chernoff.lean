import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The exact Chernoff form of the binomial tail, for the upper bound in Erdős problem 530

This is Lemma 3.1′ of `experiments/erdos530/upper-reopt/NOTES.md`. It replaces the compact form of
the transcript lemma in Phal–Gemini's proof of `ℓ(N) < (1 - δ') √N`; the architecture of that proof
is theirs.

For `0 < ε < 1` and `0 < δ ≤ ε / (1 - ε)`,
`∑_{b ≥ ετ} C(τ, b) δ ^ b ≤ exp (τ (H(ε) + ε log δ))`, where `H` is the natural-log binary entropy
`Real.binEntropy`. The statement is slightly more general than the notes: `τ = 0` is allowed and
`ε < 1` replaces `ε < 1 / 2`.
-/

namespace ErdosSwarm.Erdos530

open Finset Real

/-- **Lemma 3.1′.** With `μ = ε / ((1 - ε) δ) ≥ 1`, each term with `b ≥ ετ` is at most
`μ ^ (-ετ) * C(τ, b) (μ δ) ^ b`. The binomial theorem sums these over all `b ≤ τ` to
`μ ^ (-ετ) (1 + μ δ) ^ τ`, which equals the right-hand side because `1 + μ δ = 1 / (1 - ε)`. -/
theorem sum_choose_mul_pow_le_exp_binEntropy {τ : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hδ : 0 < δ) (hδε : δ ≤ ε / (1 - ε)) :
    ∑ b ∈ (Finset.range (τ + 1)).filter (fun b : ℕ => ε * τ ≤ b), (τ.choose b : ℝ) * δ ^ b
      ≤ Real.exp (τ * (Real.binEntropy ε + ε * Real.log δ)) := by
  have h1 : 0 < 1 - ε := sub_pos.mpr hε'
  set μ : ℝ := ε / ((1 - ε) * δ) with hμ
  have hμpos : 0 < μ := by positivity
  have hμ1 : 1 ≤ μ := by
    rw [hμ, one_le_div (by positivity)]
    calc (1 - ε) * δ ≤ (1 - ε) * (ε / (1 - ε)) := by gcongr
      _ = ε := by field_simp
  have hμδ : μ * δ + 1 = (1 - ε)⁻¹ := by
    rw [hμ]
    field_simp
    ring
  calc ∑ b ∈ (range (τ + 1)).filter (fun b : ℕ => ε * τ ≤ b), (τ.choose b : ℝ) * δ ^ b
      ≤ ∑ b ∈ (range (τ + 1)).filter (fun b : ℕ => ε * τ ≤ b),
          μ ^ (-(ε * τ)) * ((μ * δ) ^ b * 1 ^ (τ - b) * (τ.choose b : ℝ)) := by
        refine sum_le_sum fun b hb => ?_
        have hb' : ε * τ ≤ b := (mem_filter.mp hb).2
        have hone : 1 ≤ μ ^ (-(ε * τ)) * μ ^ b := by
          rw [← rpow_natCast, ← rpow_add hμpos]
          exact one_le_rpow hμ1 (by linarith)
        calc (τ.choose b : ℝ) * δ ^ b = 1 * ((τ.choose b : ℝ) * δ ^ b) := (one_mul _).symm
          _ ≤ μ ^ (-(ε * τ)) * μ ^ b * ((τ.choose b : ℝ) * δ ^ b) := by gcongr
          _ = μ ^ (-(ε * τ)) * ((μ * δ) ^ b * 1 ^ (τ - b) * (τ.choose b : ℝ)) := by
            rw [mul_pow]
            ring
    _ ≤ ∑ b ∈ range (τ + 1), μ ^ (-(ε * τ)) * ((μ * δ) ^ b * 1 ^ (τ - b) * (τ.choose b : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => by positivity
    _ = μ ^ (-(ε * τ)) * (μ * δ + 1) ^ τ := by rw [← mul_sum, ← add_pow]
    _ = exp (τ * (binEntropy ε + ε * log δ)) := by
        rw [hμδ, ← rpow_natCast, rpow_def_of_pos hμpos, rpow_def_of_pos (inv_pos.mpr h1),
          ← exp_add, hμ, log_div hε.ne' (mul_pos h1 hδ).ne', log_mul h1.ne' hδ.ne', binEntropy,
          log_inv, log_inv]
        ring_nf

end ErdosSwarm.Erdos530
