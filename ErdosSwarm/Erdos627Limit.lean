import FormalConjectures.ErdosProblems.«627»

/-!
# Erdős Problem 627: the `theta` and `limit_bounds` variants from `lower` and `upper`

If `f(n) ≥ (1/4 - ε)·n/log₂² n` and `f(n) ≤ (4 + ε)·n/log₂² n` eventually for every `ε > 0`,
then any limit of `f(n)/(n/log₂² n)` lies in `[1/4, 4]`, and `f(n) = Θ(n/log₂² n)`.
-/

namespace ErdosSwarm.Erdos627

open Filter _root_.Erdos627
open scoped Topology Asymptotics

/-- `n / log₂² n` is eventually positive. -/
theorem eventually_pos_div_logb_sq :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) / Real.logb 2 n ^ 2 := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) hn'
  positivity

theorem bounds_of_lower_upper
    (hl : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (1 / 4 - ε) * ((n : ℝ) / Real.logb 2 n ^ 2) ≤ maxChromaticCliqueRatio n)
    (hu : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      maxChromaticCliqueRatio n ≤ (4 + ε) * ((n : ℝ) / Real.logb 2 n ^ 2)) :
    (∀ L : ℝ, Tendsto (fun n : ℕ ↦ maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2))
      atTop (𝓝 L) → 1 / 4 ≤ L ∧ L ≤ 4) ∧
    (fun n : ℕ ↦ maxChromaticCliqueRatio n) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 n ^ 2) := by
  refine ⟨fun L hL => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have : 1 / 4 - ε / 2 ≤ L := by
      refine ge_of_tendsto hL ?_
      filter_upwards [hl (ε / 2) (by positivity), eventually_pos_div_logb_sq] with n h1 h2
      rwa [le_div_iff₀ h2]
    linarith
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have : L ≤ 4 + ε / 2 := by
      refine le_of_tendsto hL ?_
      filter_upwards [hu (ε / 2) (by positivity), eventually_pos_div_logb_sq] with n h1 h2
      rwa [div_le_iff₀ h2]
    linarith
  · refine Asymptotics.IsBigO.of_bound 5 ?_
    filter_upwards [hu 1 one_pos, hl (1 / 8) (by norm_num), eventually_pos_div_logb_sq]
      with n h1 h2 h3
    have hf : 0 ≤ maxChromaticCliqueRatio n := le_trans (by nlinarith) h2
    rw [Real.norm_of_nonneg hf, Real.norm_of_nonneg h3.le]
    linarith
  · refine Asymptotics.IsBigO.of_bound 8 ?_
    filter_upwards [hl (1 / 8) (by norm_num), eventually_pos_div_logb_sq] with n h2 h3
    have hf : 0 ≤ maxChromaticCliqueRatio n := le_trans (by nlinarith) h2
    rw [Real.norm_of_nonneg hf, Real.norm_of_nonneg h3.le]
    linarith

end ErdosSwarm.Erdos627
