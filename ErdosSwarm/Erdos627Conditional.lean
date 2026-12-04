import ErdosSwarm.Erdos627Parameters
import ErdosSwarm.Erdos627RamseyGrowth

/-!
# Upper coefficients and off-diagonal Ramsey growth for Erdős problem 627

For `c ≥ 0`, the eventual upper bounds on the chromatic-to-clique ratio with
every coefficient above `c²` are equivalent to uniform bounds on
`log₂ R(a+1,b+1)` with every slope above `c` in `√(ab)` and a slope-dependent
additive constant. The greedy colouring uses `R(k+1,t)` as the threshold for
an independent colour class of size `t` in a graph of clique number at most `k`.
-/

namespace ErdosSwarm.Erdos627

open Filter Real SimpleGraph
open scoped Topology

/-- Uniform off-diagonal Ramsey bounds with every slope above `ℓ ≥ 0` give
the eventual upper coefficient `ℓ² + ε` for every positive `ε`. -/
theorem upper_of_uniform_ramsey_slopes {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hR : ∀ c > ℓ, ∃ D : ℝ, ∀ a b : ℕ, logb 2 (classicalRamsey (a + 1) (b + 1) : ℝ) ≤
      c * √((a : ℝ) * b) + D) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      _root_.Erdos627.maxChromaticCliqueRatio n ≤ (ℓ ^ 2 + ε) * ((n : ℝ) / logb 2 n ^ 2) := by
  intro ε hε
  let C := ℓ ^ 2 + ε / 2
  have hC : 0 < C := add_pos_of_nonneg_of_pos (sq_nonneg _) (half_pos hε)
  have hgap : ℓ < √C := lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨c, hc, hcC⟩ := exists_between hgap
  have hc0 := hℓ.trans_lt hc
  obtain ⟨D, hD⟩ := hR c hc
  have hthreshold (k t : ℕ) (ht : 0 < t) :
      (classicalRamsey (k + 1) t : ℝ) ≤
        (2 : ℝ) ^ D * 2 ^ (c * √((k : ℝ) * ((t - 1 : ℕ) : ℝ))) := by
    rw [← rpow_add (by norm_num : (0 : ℝ) < 2), add_comm D]
    rcases Nat.eq_zero_or_pos (classicalRamsey (k + 1) t) with hz | hpos
    · rw [hz, Nat.cast_zero]
      positivity
    · apply (logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr hpos)).1
      simpa only [Nat.sub_add_cancel ht] using hD k (t - 1)
  have hparams := exists_t_of_threshold_le_rpow (M := fun k t => classicalRamsey (k + 1) t)
    (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) D) hc0.le hC hcC (half_pos hε) hthreshold
  filter_upwards [hparams] with n hn
  refine maxChromaticCliqueRatio_le_of_induced_indepNum (by positivity) fun G hk => ?_
  obtain ⟨t, ht, hbound⟩ := hn G.cliqueNum hk
  refine ⟨t, classicalRamsey (G.cliqueNum + 1) t, ht, ?_, ?_⟩
  · intro s hs
    have hcard : classicalRamsey (G.cliqueNum + 1) t ≤ Fintype.card s := by
      rwa [Fintype.card_coe]
    have h := cliqueNum_or_indepNum_of_classicalRamsey_le_card (G.induce (s : Set (Fin n))) hcard
    exact h.resolve_left (not_le.mpr (Nat.lt_succ_of_le (G.cliqueNum_induce_le _)))
  · simpa only [C, add_assoc, add_halves, mul_right_comm (ℓ ^ 2 + ε)] using hbound

/-- The eventual upper coefficients of `f` determine, and are determined by,
uniform upper slopes of `log₂ R(a+1,b+1)` as a function of `√(ab)`. -/
theorem eventually_upper_iff_uniform_ramsey_slopes {c : ℝ} (hc : 0 ≤ c) :
    (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      _root_.Erdos627.maxChromaticCliqueRatio n ≤ (c ^ 2 + ε) * ((n : ℝ) / logb 2 n ^ 2)) ↔
    ∀ d > c, ∃ D : ℝ, ∀ a b : ℕ, logb 2 (classicalRamsey (a + 1) (b + 1) : ℝ) ≤
      d * √((a : ℝ) * b) + D := by
  refine ⟨?_, upper_of_uniform_ramsey_slopes hc⟩
  intro hu d hd
  have hd0 := hc.trans hd.le
  have hgap : 0 < d ^ 2 - c ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hd hc (by decide))
  have h := hu (d ^ 2 - c ^ 2) hgap
  rw [add_sub_cancel _ _] at h
  simpa only [sqrt_sq hd0] using exists_logb_classicalRamsey_le_of_eventually_upper (sq_nonneg d) h

/-- Under the two Ramsey hypotheses of the conditional variant, the upper
coefficient is `ℓ² + ε` for every positive `ε`. -/
theorem upper_of_tendsto_logb_diagonalRamsey {ℓ : ℝ}
    (hR : ∀ s t k : ℕ, s * t ≤ k ^ 2 → classicalRamsey s t ≤ diagonalRamsey k)
    (hlim : Tendsto (fun k : ℕ ↦ logb 2 (diagonalRamsey k : ℝ) / (k : ℝ)) atTop (𝓝 ℓ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      _root_.Erdos627.maxChromaticCliqueRatio n ≤ (ℓ ^ 2 + ε) * ((n : ℝ) / logb 2 n ^ 2) := by
  have hℓ : 0 ≤ ℓ := ge_of_tendsto' hlim fun k => by unfold logb; positivity
  exact upper_of_uniform_ramsey_slopes hℓ fun c hc =>
    exists_logb_classicalRamsey_le_of_tendsto_diagonalRamsey ℓ hR hlim (hℓ.trans_lt hc) hc

end ErdosSwarm.Erdos627
