import ErdosSwarm.Erdos530Gap93.Data

/-!
# The numerical rows C0 and G2′ of the 93/100 plan for Erdős #530

`first_error` (C0) and `group_exclusion` (G2′) are the rational checks of
`experiments/erdos530/upper-slope2/NOTES.md` §§1, 5 at `m₀ = 2^166`, stated as in `Plan.lean`.
The square root `√(2^166) = 2^83` is exact and `√(L₁/2^166) ≤ 1/2^59`. The second exclusion
is quadratic in `b` with negative leading coefficient, so it is checked at `b = 5/6, 1`.
The width row W0′ is `width_row` in `WidthRow.lean`.
-/

namespace ErdosSwarm.Erdos530Gap93

noncomputable section

private theorem sqrt_m0 : Real.sqrt (2 ^ 166) = 2 ^ 83 := by
  rw [show (2 : ℝ) ^ 166 = (2 ^ 83) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private theorem delta_val : (delta : ℝ) = 29243 / 216000 := rfl

/-- C0. `E₁ < ξ²`, `L₁² ≤ 2 m₀` and `κ - f₁ ≥ 43/50`. -/
theorem first_error :
    firstError < xi ^ 2 ∧ (firstLevel : ℝ) ^ 2 ≤ 2 * 2 ^ 166 ∧ 43 / 50 ≤ kappa - firstFrac := by
  have hs : Real.sqrt ((firstLevel : ℝ) / 2 ^ 166) ≤ 1 / 2 ^ 59 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num [firstLevel]
  refine ⟨?_, ?_, ?_⟩
  · simp only [firstError, sqrt_m0]
    norm_num [capC, firstLevel, xi] at hs ⊢
    linarith
  · norm_num [firstLevel]
  · norm_num [kappa, q, gamma, firstFrac, firstLevel, delta_val]

private theorem groupT_expand (b : ℝ) :
    groupT (1 - (delta : ℝ) * b) b =
      1 + b * (2 - 2 * (delta : ℝ) - 5 / 2 * xi) + b ^ 2 * ((delta : ℝ) ^ 2 - 9 / 2 * delta) := by
  unfold groupT; ring

/-- G2′. The exclusions (2). The second one only needs both endpoints `b = 5/6, 1`. -/
theorem group_exclusion :
    2 + xi ^ 2 < groupT (43 / 50) 1 ∧
      ∀ b ∈ Set.Icc (5 / 6 : ℝ) 1, 2 + xi ^ 2 < groupT (1 - (delta : ℝ) * b) b := by
  refine ⟨by norm_num [groupT, xi], fun b hb => ?_⟩
  rw [groupT_expand, delta_val]
  norm_num [xi]
  nlinarith [mul_nonneg (sub_nonneg.2 hb.1) (sub_nonneg.2 hb.2)]

end

end ErdosSwarm.Erdos530Gap93
