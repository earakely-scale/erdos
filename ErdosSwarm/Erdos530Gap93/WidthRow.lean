import ErdosSwarm.Erdos530Gap93.RowParameters

/-!
# The numerical width row for the 93/100 bound in Erdős #530

At `m₀ = 2^166` and `L = 9 * 2^26`, both square roots in the error terms are
rational. For the grid inequality, `23/21 ≤ √(6/5)` gives a rational upper
bound on the left side. This verifies the row used in Lemma 7 of
`experiments/erdos530/upper-slope2/NOTES.md`, §§5–6.
-/

namespace ErdosSwarm.Erdos530Gap93

/-- Value at zero of the five-tent kernel, including the diagonal term. -/
theorem W_zero : W 0 = 281420775 / 4100096 := by
  norm_num [W, K, broad, tents, Int.fract, List.sum_cons]

private theorem sqrt_host : Real.sqrt ((2 : ℝ) ^ 166) = 2 ^ 83 := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  norm_num

private theorem sqrt_level : Real.sqrt (lastLevel / (2 : ℝ) ^ 166) = 3 / 2 ^ 70 := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  norm_num [lastLevel]

/-- W0′. The numerical row of Lemma 7: `ω ≤ η²/4`, `U₀+U₁+U₂ < ξ²`, the grid inequality
with `R_min = 6/5`, `κ - f ≥ q + η`, and the side conditions `128 R_* ≤ m₀`,
`1024 L² ≤ A m₀`, `1 + ρ + ξ < C`. -/
theorem width_row :
    capA * (1 + 8 * 1024 * (lastLevel : ℝ) ^ 3) / 2 ^ 166 ≤ eta ^ 2 / 4 ∧
    errU0 + errU1 + errU2 < xi ^ 2 ∧
    W 0 * (errU0 / Real.sqrt (6 / 5) + errU1 + errU2 * maxRadius) < 2 * (1 - rho) * eta ∧
    q + eta ≤ kappa - finalFrac ∧ 128 * maxRadius ≤ 2 ^ 166 ∧
    1024 * (lastLevel : ℝ) ^ 2 ≤ capA * 2 ^ 166 ∧ 1 + rho + xi < capC := by
  have hrad : (23 / 21 : ℝ) ≤ Real.sqrt (6 / 5) := Real.le_sqrt_of_sq_le (by norm_num)
  have hU : 0 ≤ errU0 := by
    unfold errU0 capJ capC
    positivity
  have hdiv : errU0 / Real.sqrt (6 / 5) ≤ errU0 / (23 / 21) :=
    div_le_div_of_nonneg_left hU (by norm_num) hrad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [capA, lastLevel, eta]
  · rw [errU0, errU2, sqrt_host, sqrt_level]
    norm_num [capJ, capC, capA, lastLevel, errU1, xi]
  · rw [W_zero]
    calc
      _ ≤ 281420775 / 4100096 * (errU0 / (23 / 21) + errU1 + errU2 * maxRadius) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hdiv le_rfl) le_rfl) (by norm_num)
      _ < _ := by
        rw [errU0, errU2, sqrt_host, sqrt_level]
        norm_num [capJ, capC, capA, lastLevel, errU1, maxRadius, delta, eta, rho]
  · norm_num [q, kappa, delta, gamma, eta, finalFrac, capA, lastLevel]
  · norm_num [maxRadius, delta, eta, rho]
  · norm_num [lastLevel, capA]
  · norm_num [rho, xi, capC]

end ErdosSwarm.Erdos530Gap93
