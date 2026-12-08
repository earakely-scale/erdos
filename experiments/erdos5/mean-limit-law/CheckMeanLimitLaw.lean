import ErdosSwarm

/-! # The first-moment bound and its simultaneous truncations for Erdős #5 -/

open Filter MeasureTheory ErdosSwarm.Erdos5
open scoped ENNReal Topology

example {M : ℝ}
    (hM : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ M + ε) :
    ∃ (μ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) ∧
      (∫⁻ x : ℝ, ENNReal.ofReal x ∂(μ : Measure ℝ)) ≤ ENNReal.ofReal M :=
  exists_tendsto_lintegral_le_of_frequently_add hM

example :
    ∃ (μ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) ∧
      (∫⁻ x : ℝ, ENNReal.ofReal x ∂(μ : Measure ℝ)) ≤ 1 :=
  exists_tendsto_lintegral_le_one

example {M : ℝ}
    (hM : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ M + ε) :
    ∃ (μ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) ∧
      ∀ R : ℝ, (∫⁻ x, ENNReal.ofReal (min x R) ∂(μ : Measure ℝ)) ≤ ENNReal.ofReal M := by
  obtain ⟨μ, φ, hφ, hlim, hmom⟩ := exists_tendsto_lintegral_le_of_frequently_add hM
  exact ⟨μ, φ, hφ, hlim, fun R =>
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left x R)).trans hmom⟩

#print axioms ErdosSwarm.Erdos5.exists_tendsto_lintegral_le_of_frequently_add
#print axioms ErdosSwarm.Erdos5.exists_tendsto_lintegral_le_one
