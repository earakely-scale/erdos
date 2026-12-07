import ErdosSwarm

/-! Root-import checks: weak limits of the empirical gap laws are carried by the limit points. -/

open ErdosSwarm.Erdos5 Filter MeasureTheory Set Metric
open scoped ENNReal Topology

-- (a) Support and ball forms.
example {φ : ℕ → ℕ} {μ : ProbabilityMeasure ℝ} (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :
    (μ : Measure ℝ).support ⊆ _root_.Erdos5.limitPointSet :=
  support_subset_limitPointSet hφ hμ

example {φ : ℕ → ℕ} {μ : ProbabilityMeasure ℝ} (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) {x : ℝ}
    (hx : ∀ ε > 0, 0 < (μ : Measure ℝ) (ball x ε)) : x ∈ _root_.Erdos5.limitPointSet :=
  mem_limitPointSet_of_forall_ball_pos hφ hμ hx

-- (b) The limit law is carried by the limit points.
example {φ : ℕ → ℕ} {μ : ProbabilityMeasure ℝ} (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :
    (μ : Measure ℝ) _root_.Erdos5.limitPointSetᶜ = 0 ∧
      (μ : Measure ℝ) _root_.Erdos5.limitPointSet = 1 :=
  ⟨measure_compl_limitPointSet_eq_zero hφ hμ, measure_limitPointSet_eq_one hφ hμ⟩

-- (a) and (b) applied along the subsequence that Prokhorov's theorem provides: some weak
-- limit exists, its support is a nonempty subset of the limit points.
example : ∃ μ : ProbabilityMeasure ℝ,
    (μ : Measure ℝ).support ⊆ _root_.Erdos5.limitPointSet ∧
      (μ : Measure ℝ) _root_.Erdos5.limitPointSet = 1 := by
  obtain ⟨μ, ψ, hψ, hμ⟩ := exists_tendsto_empiricalGapLaw_subseq id
  exact ⟨μ, support_subset_limitPointSet hψ.tendsto_atTop hμ,
    measure_limitPointSet_eq_one hψ.tendsto_atTop hμ⟩

-- The same along any strictly increasing prefix lengths φ: the extracted indices φ ∘ ψ tend
-- to infinity, so (a) applies to the weak limit of that subsequence.
example (φ : ℕ → ℕ) (hφ : StrictMono φ) : ∃ (μ : ProbabilityMeasure ℝ) (ψ : ℕ → ℕ),
    StrictMono ψ ∧ Tendsto (fun k => φ (ψ k)) atTop atTop ∧
      (μ : Measure ℝ).support ⊆ _root_.Erdos5.limitPointSet := by
  obtain ⟨μ, ψ, hψ, hμ⟩ := exists_tendsto_empiricalGapLaw_subseq φ
  have hφψ : Tendsto (fun k => φ (ψ k)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  exact ⟨μ, ψ, hψ, hφψ, support_subset_limitPointSet hφψ hμ⟩

-- This recovers, by a different route, that some limit point exists.
example : _root_.Erdos5.limitPointSet.Nonempty := by
  obtain ⟨μ, ψ, hψ, hμ⟩ := exists_tendsto_empiricalGapLaw_subseq id
  apply nonempty_of_measure_ne_zero (μ := (μ : Measure ℝ))
  rw [measure_limitPointSet_eq_one hψ.tendsto_atTop hμ]
  exact one_ne_zero

-- The finite-entry bound behind (a): a ball avoided from index n₀ on has mass ≤ n₀/(N+1).
example {x ε : ℝ} {n₀ : ℕ} (h : ∀ n ≥ n₀, _root_.Erdos5.normalizedGap n ∉ ball x ε) (N : ℕ) :
    (empiricalGapLaw N : Measure ℝ) (ball x ε) ≤ ENNReal.ofReal (n₀ / (N + 1)) :=
  empiricalGapLaw_ball_le h N

-- (c) Conditional #5, via `type_of%` and spelled out.
example {φ : ℕ → ℕ} {μ : ProbabilityMeasure ℝ} (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ))
    (hpos : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < (μ : Measure ℝ) (Ioo a b)) :
    type_of% @_root_.Erdos5.erdos_5 :=
  erdos_5_of_tendsto_of_forall_Ioo_pos hφ hμ hpos

example {φ : ℕ → ℕ} {μ : ProbabilityMeasure ℝ} (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ))
    (hpos : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < (μ : Measure ℝ) (Ioo a b)) :
    ∀ C : ℝ, 0 ≤ C → ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => _root_.Erdos5.normalizedGap (n i)) atTop (𝓝 C) :=
  erdos_5_of_tendsto_of_forall_Ioo_pos hφ hμ hpos

-- (d) Gallagher-type conditional, for the whole sequence (φ = id).
example {μ : ProbabilityMeasure ℝ} (hμ : Tendsto empiricalGapLaw atTop (𝓝 μ))
    (hexp : (μ : Measure ℝ) = ProbabilityTheory.expMeasure 1) :
    type_of% @_root_.Erdos5.erdos_5 :=
  erdos_5_of_tendsto_expMeasure tendsto_id hμ hexp

-- The exponential law charges intervals inside [0, ∞), e.g. (0, 1) and (2, 3).
example : 0 < ProbabilityTheory.expMeasure 1 (Ioo 0 1) :=
  expMeasure_one_Ioo_pos le_rfl zero_lt_one

example : 0 < ProbabilityTheory.expMeasure 1 (Ioo 2 3) :=
  expMeasure_one_Ioo_pos zero_le_two (by norm_num)

-- The hypothesis `0 ≤ a` in (c) cannot be dropped for the exponential law: it gives
-- no mass to the negative half-line.
example : ProbabilityTheory.expMeasure 1 (Ioo (-2) (-1)) = 0 := by
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    withDensity_apply _ measurableSet_Ioo]
  calc ∫⁻ x in Ioo (-2 : ℝ) (-1), ProbabilityTheory.gammaPDF 1 1 x
      = ∫⁻ _ in Ioo (-2 : ℝ) (-1), 0 := setLIntegral_congr_fun measurableSet_Ioo
        fun x hx => ProbabilityTheory.gammaPDF_of_neg (by linarith [hx.2])
    _ = 0 := lintegral_zero

#print axioms ErdosSwarm.Erdos5.exists_ball_eventually_notMem
#print axioms ErdosSwarm.Erdos5.empiricalGapLaw_ball_le
#print axioms ErdosSwarm.Erdos5.measure_ball_eq_zero_of_tendsto
#print axioms ErdosSwarm.Erdos5.support_subset_limitPointSet
#print axioms ErdosSwarm.Erdos5.mem_limitPointSet_of_forall_ball_pos
#print axioms ErdosSwarm.Erdos5.measure_compl_limitPointSet_eq_zero
#print axioms ErdosSwarm.Erdos5.measure_limitPointSet_eq_one
#print axioms ErdosSwarm.Erdos5.erdos_5_of_tendsto_of_forall_Ioo_pos
#print axioms ErdosSwarm.Erdos5.expMeasure_one_Ioo_pos
#print axioms ErdosSwarm.Erdos5.erdos_5_of_tendsto_expMeasure
