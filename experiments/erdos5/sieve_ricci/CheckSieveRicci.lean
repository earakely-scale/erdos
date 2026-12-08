import ErdosSwarm

/-! Root-import checks for the conditional Erdős–Ricci reduction from a sieve bound. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace CheckSieveRicci

open ErdosSwarm.Erdos5

/-- The hypothesis, written out. -/
example (K : ℝ≥0) : SieveBound K ↔ ∀ a b : ℝ, a < b → ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
    (empiricalGapLaw N : Measure ℝ).real (Ioo a b) ≤ K * (b - a) + η := Iff.rfl

/-- The conclusion is literally FC `erdos_ricci`. -/
example (K : ℝ≥0) (hK : SieveBound K) : type_of% @_root_.Erdos5.erdos_5.variants.erdos_ricci :=
  erdos_ricci_of_sieveBound hK

/-- The same conclusion, written out. -/
example (K : ℝ≥0) (hK : SieveBound K) : 0 < volume _root_.Erdos5.limitPointSet :=
  erdos_ricci_of_sieveBound hK

/-- Quantitative form with `K = 3`: the limit points have measure at least `1 / 3`. -/
example (hK : SieveBound 3) : (3 : ℝ≥0∞)⁻¹ ≤ volume _root_.Erdos5.limitPointSet := by
  simpa using inv_le_volume_limitPointSet_of_sieveBound hK

/-- The measure comparison along the full sequence. -/
example (K : ℝ≥0) (hK : SieveBound K) (μ : ProbabilityMeasure ℝ)
    (hμ : Tendsto empiricalGapLaw atTop (𝓝 μ)) : (μ : Measure ℝ) ≤ K • volume :=
  le_smul_volume_of_sieveBound (φ := id) hK tendsto_id hμ

/-- The general comparison lemma on a concrete law: the uniform law on `[0, 1]` has
`μ (a, b] ≤ b - a`. -/
example : (volume.restrict (Icc (0 : ℝ) 1)) ≤ (1 : ℝ≥0) • volume := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  refine le_smul_volume_of_Ioc fun a b hab => ?_
  rw [Measure.restrict_apply measurableSet_Ioc, NNReal.coe_one, one_mul]
  calc volume (Ioc a b ∩ Icc 0 1) ≤ volume (Ioc a b) := measure_mono inter_subset_left
    _ = ENNReal.ofReal (b - a) := Real.volume_Ioc

#print axioms le_smul_volume_of_Ioc
#print axioms le_smul_volume_of_sieveBound
#print axioms inv_le_volume_limitPointSet_of_sieveBound
#print axioms erdos_ricci_of_sieveBound

end CheckSieveRicci
