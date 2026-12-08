import ErdosSwarm.Erdos5PrefixMeanFrequency
import ErdosSwarm.Erdos5SieveSmallGap

/-!
# A weak limit of normalized prime gaps with first moment at most one

Choose increasing prefix lengths with mean at most `M + 1 / (k + 1)`, and take a weakly
convergent subsequence of their empirical laws. Every bounded truncation of the first moment
of this one law is at most `M`. Monotone convergence removes the truncation.
The frequent prefix-mean estimate gives the unconditional case `M = 1`.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ErdosSwarm.Erdos5

/-- If arbitrarily long prefixes have mean at most `M + ε` for each positive `ε`, their
empirical laws converge along strictly increasing indices to a law with first moment at most `M`. -/
theorem exists_tendsto_lintegral_le_of_frequently_add {M : ℝ}
    (hM : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ M + ε) :
    ∃ (μ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) ∧
      (∫⁻ x : ℝ, ENNReal.ofReal x ∂(μ : Measure ℝ)) ≤ ENNReal.ofReal M := by
  -- The empirical law indexed by N contains the first N + 1 gaps.
  have hgood (k : ℕ) : ∃ᶠ N : ℕ in atTop,
      normalizedGapMean (N + 1) ≤ M + 1 / ((k : ℝ) + 1) := by
    have h := hM (1 / ((k : ℝ) + 1)) (by positivity)
    rwa [← map_add_atTop_eq_nat 1, frequently_map] at h
  obtain ⟨N, hN, hmean⟩ := extraction_forall_of_frequently hgood
  obtain ⟨μ, ψ, hψ, hlim⟩ := exists_tendsto_empiricalGapLaw_subseq N
  refine ⟨μ, N ∘ ψ, hN.comp hψ, hlim, ?_⟩
  have herr : Tendsto (fun k => M + 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 M) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hψ.tendsto_atTop).const_add M
  have htrunc (R : ℝ) :
      (∫⁻ x, ENNReal.ofReal (min x R) ∂(μ : Measure ℝ)) ≤ ENNReal.ofReal M := by
    have ht := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim) (clampAt R)
    apply le_of_tendsto_of_tendsto' ht ((ENNReal.continuous_ofReal.tendsto M).comp herr)
    intro k
    exact (lintegral_min_empiricalGapLaw_le (N (ψ k)) R).trans
      (ENNReal.ofReal_le_ofReal (hmean (ψ k)))
  calc
    (∫⁻ x : ℝ, ENNReal.ofReal x ∂(μ : Measure ℝ)) ≤
        ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (min x (n : ℝ)) ∂(μ : Measure ℝ) := by
      apply lintegral_mono
      intro x
      obtain ⟨n, hn⟩ := exists_nat_ge x
      simpa only [min_eq_left hn] using
        (le_iSup (fun n : ℕ => ENNReal.ofReal (min x (n : ℝ))) n)
    _ = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min x (n : ℝ)) ∂(μ : Measure ℝ) :=
      lintegral_iSup (fun _ => by fun_prop) fun _ _ h x =>
        ENNReal.ofReal_le_ofReal (min_le_min_left x (Nat.cast_le.mpr h))
    _ ≤ ENNReal.ofReal M := iSup_le fun n => htrunc n

/-- The normalized prime gaps have a subsequential empirical law with first moment at most one. -/
theorem exists_tendsto_lintegral_le_one :
    ∃ (μ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) ∧
      (∫⁻ x : ℝ, ENNReal.ofReal x ∂(μ : Measure ℝ)) ≤ 1 := by
  simpa only [ENNReal.ofReal_one] using
    exists_tendsto_lintegral_le_of_frequently_add (M := 1)
      (fun _ hε => frequently_normalizedGapMean_le hε)

end ErdosSwarm.Erdos5
