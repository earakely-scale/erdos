import ErdosSwarm.Erdos530Gap9295.Data
import ErdosSwarm.Erdos530Gap93.WidthRow

/-!
# The numerical rows C0, G2′ and W0′ of the 0.9295 row of Erdős #530

The rational checks of `experiments/erdos530/upper-slope2/NOTES.md` §§1, 5 at `m₀ = 2^240`,
`L₁ = 17·2^64`, `L = 2^44` and `ξ = 1/1024` (the four-fifths split), as Gap93's `Rows.lean`
and `WidthRow.lean` state them for their row:
* C0 `first_error`: `E₁ < ξ²`, `L₁² ≤ 2 m₀` and `κ - f₁ ≥ 43/50`;
* G2′ `group_exclusion`: the exclusions (2), the second one on `4/5 ≤ b ≤ 1`, where it is
  quadratic in `b` with negative leading coefficient, so the endpoints suffice;
* W0′ `width_row`: the numerical row of Lemma 7 with `R_min = 5/4`.
The square roots are exact (`√m₀ = 2^120`, `√(L/m₀) = 2^-98`) or rationally bounded
(`√(L₁/m₀) ≤ 5/2^88`, `√(5/4) ≥ 559/500`). `experiments/erdos530/plan-9295/rows.py` checks the
same row in exact rationals.
-/

namespace ErdosSwarm.Erdos530Gap9295

open ErdosSwarm.Erdos530Gap93 (W capA capC recordFrac)

noncomputable section

/-- The error `E₁` of the first refinement at `m₀ = 2^240`. -/
def firstError : ℝ :=
  let m0 : ℝ := 2 ^ 240
  let L1 : ℝ := firstLevel
  32 * capC ^ 2 / (3 * Real.sqrt m0) + 2 * capC * L1 * (601 / m0 + 6 / Real.sqrt m0) +
    96 * 18 * Real.sqrt (L1 / m0) + (400 * L1 ^ 3 + 1) / m0

/-- The rational checks (2) of slope2 §1 with `T(z,b) = z² + b(2z - (5/2)(1+ξ-z))`, `ξ = 1/1024`. -/
def groupT (z b : ℝ) : ℝ := z ^ 2 + b * (2 * z - 5 / 2 * (1 + xi - z))

/-- The error terms (7) at `m₀ = 2^240`, `L = 2^44` and the certified radius range. -/
def capJ : ℝ := 32 * (lastLevel : ℝ) ^ 2 + 8 * lastLevel
def errU0 : ℝ := (1024 * capC ^ 2 * capJ / (6 * lastLevel) + 24 * capC * (lastLevel : ℝ) ^ 2) /
  Real.sqrt (2 ^ 240)
def errU1 : ℝ := 2 * capC * lastLevel * (1 + 300 * capJ) / 2 ^ 240
def errU2 : ℝ := 96 * 17 * Real.sqrt (lastLevel / 2 ^ 240) +
  (208 * 1024 * capA * (lastLevel : ℝ) ^ 3 + capC) / 2 ^ 240
def maxRadius : ℝ := 2 * (delta : ℝ) / eta + rho

theorem sqrt_m0 : Real.sqrt (2 ^ 240) = 2 ^ 120 := by
  rw [show (2 : ℝ) ^ 240 = (2 ^ 120) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_level : Real.sqrt (lastLevel / (2 : ℝ) ^ 240) = 1 / 2 ^ 98 := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  norm_num [lastLevel]

theorem delta_val : (delta : ℝ) = 97951 / 720000 := rfl

/-- C0. `E₁ < ξ²`, `L₁² ≤ 2 m₀` and `κ - f₁ ≥ 43/50`. -/
theorem first_error :
    firstError < xi ^ 2 ∧ (firstLevel : ℝ) ^ 2 ≤ 2 * 2 ^ 240 ∧ 43 / 50 ≤ kappa - firstFrac := by
  have hs : Real.sqrt ((firstLevel : ℝ) / 2 ^ 240) ≤ 5 / 2 ^ 88 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num [firstLevel]
  refine ⟨?_, ?_, ?_⟩
  · simp only [firstError, sqrt_m0]
    norm_num [capC, firstLevel, xi] at hs ⊢
    linarith
  · norm_num [firstLevel]
  · norm_num [kappa, q, gamma, firstFrac, firstLevel, delta_val]

theorem groupT_expand (b : ℝ) :
    groupT (1 - (delta : ℝ) * b) b =
      1 + b * (2 - 2 * (delta : ℝ) - 5 / 2 * xi) + b ^ 2 * ((delta : ℝ) ^ 2 - 9 / 2 * delta) := by
  unfold groupT; ring

/-- G2′. The exclusions (2). The second one only needs both endpoints `b = 4/5, 1`. -/
theorem group_exclusion :
    2 + xi ^ 2 < groupT (43 / 50) 1 ∧
      ∀ b ∈ Set.Icc (4 / 5 : ℝ) 1, 2 + xi ^ 2 < groupT (1 - (delta : ℝ) * b) b := by
  refine ⟨by norm_num [groupT, xi], fun b hb => ?_⟩
  rw [groupT_expand, delta_val]
  norm_num [xi]
  nlinarith [mul_nonneg (sub_nonneg.2 hb.1) (sub_nonneg.2 hb.2)]

/-- W0′. The numerical row of Lemma 7: `ω ≤ η²/4`, `U₀+U₁+U₂ < ξ²`, the grid inequality
with `R_min = 5/4`, `κ - f ≥ q + η`, and the side conditions `128 R_* ≤ m₀`,
`1024 L² ≤ A m₀`, `1 + ρ + ξ < C`. -/
theorem width_row :
    capA * (1 + 8 * 1024 * (lastLevel : ℝ) ^ 3) / 2 ^ 240 ≤ eta ^ 2 / 4 ∧
    errU0 + errU1 + errU2 < xi ^ 2 ∧
    W 0 * (errU0 / Real.sqrt (5 / 4) + errU1 + errU2 * maxRadius) < 2 * (1 - rho) * eta ∧
    q + eta ≤ kappa - finalFrac ∧ 128 * maxRadius ≤ 2 ^ 240 ∧
    1024 * (lastLevel : ℝ) ^ 2 ≤ capA * 2 ^ 240 ∧ 1 + rho + xi < capC := by
  have hrad : (559 / 500 : ℝ) ≤ Real.sqrt (5 / 4) := Real.le_sqrt_of_sq_le (by norm_num)
  have hU : 0 ≤ errU0 := by
    unfold errU0 capJ capC
    positivity
  have hdiv : errU0 / Real.sqrt (5 / 4) ≤ errU0 / (559 / 500) :=
    div_le_div_of_nonneg_left hU (by norm_num) hrad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [capA, lastLevel, eta]
  · rw [errU0, errU2, sqrt_m0, sqrt_level]
    norm_num [capJ, capC, capA, lastLevel, errU1, xi]
  · rw [Erdos530Gap93.W_zero]
    calc
      _ ≤ 281420775 / 4100096 * (errU0 / (559 / 500) + errU1 + errU2 * maxRadius) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hdiv le_rfl) le_rfl) (by norm_num)
      _ < _ := by
        rw [errU0, errU2, sqrt_m0, sqrt_level]
        norm_num [capJ, capC, capA, lastLevel, errU1, maxRadius, delta_val, eta, rho]
  · norm_num [q, kappa, delta_val, gamma, eta, finalFrac, recordFrac, capA, lastLevel]
  · norm_num [maxRadius, delta_val, eta, rho]
  · norm_num [lastLevel, capA]
  · norm_num [rho, xi, capC]

end

end ErdosSwarm.Erdos530Gap9295
