import ErdosSwarm

/-! Root-import checks: weak subsequential limits of the empirical normalized prime-gap laws are
all atomless iff short closed intervals carry uniformly little empirical mass. -/

open ErdosSwarm.Erdos5 Filter MeasureTheory Set
open scoped Topology

/-- The equivalence, both sides spelled out. -/
example :
    (∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure ℝ), StrictMono φ →
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) →
        NullSingletonClass (μ : Measure ℝ)) ↔
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ N in atTop, ∀ x : ℝ,
      (empiricalGapLaw N : Measure ℝ).real (Icc (x - δ) (x + δ)) ≤ ε :=
  forall_nullSingletonClass_iff_uniform_small_mass

/-- Reverse direction, specialized to the point `0`: a subsequential limit has no atom at `0`. -/
example (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ N in atTop, ∀ x : ℝ,
      (empiricalGapLaw N : Measure ℝ).real (Icc (x - δ) (x + δ)) ≤ ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :
    (μ : Measure ℝ) {0} = 0 :=
  (nullSingletonClass_of_uniform_small_mass h hφ hμ).measure_singleton 0

/-- Forward direction, specialized to the center `x = 0`. -/
example (h : ∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure ℝ), StrictMono φ →
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) →
        NullSingletonClass (μ : Measure ℝ)) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ N in atTop,
      (empiricalGapLaw N : Measure ℝ).real (Icc (-δ) δ) ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hN⟩ := uniform_small_mass_of_forall_nullSingletonClass h ε hε
  exact ⟨δ, hδ, hN.mono fun N hN => by simpa using hN 0⟩

/-- The full sequence is a subsequence: under the uniform bound, a full weak limit is atomless. -/
example (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ N in atTop, ∀ x : ℝ,
      (empiricalGapLaw N : Measure ℝ).real (Icc (x - δ) (x + δ)) ≤ ε)
    {μ : ProbabilityMeasure ℝ} (hμ : Tendsto empiricalGapLaw atTop (𝓝 μ)) :
    NullSingletonClass (μ : Measure ℝ) :=
  nullSingletonClass_of_uniform_small_mass h strictMono_id hμ

#print axioms forall_nullSingletonClass_iff_uniform_small_mass
#print axioms nullSingletonClass_of_uniform_small_mass
#print axioms uniform_small_mass_of_forall_nullSingletonClass
