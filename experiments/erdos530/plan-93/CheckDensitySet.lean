import ErdosSwarm

/-!
# Checks for the positive-density set with the 93/100 Sidon bound

The existence statement is restated in full: one set of positive integers with natural density
`q = 186757/216000`, whose every sufficiently long prefix `A ∩ [1,M]` has no Sidon subset of
size `(93/100) √|A ∩ [1,M]|` or more. The exact density and the exact squared-coefficient
slack are checked from the row parameters directly.
-/

open Filter Finset MeasureTheory ProbabilityTheory
open ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open scoped Topology

/-- The deterministic conclusion, restated. -/
example : ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧
    Tendsto (fun M : ℕ => ((A ∩ Set.Icc 1 M).ncard : ℝ) / M) atTop (𝓝 (186757 / 216000)) ∧
    ∀ᶠ M : ℕ in atTop, ∀ S ⊆ A ∩ Set.Icc 1 M, IsSidon S →
      (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ Set.Icc 1 M).ncard :=
  exists_density_set_sidon_bound

/-- The same set has positive natural density, and the bound holds from some `M₀` on. -/
example : ∃ A : Set ℕ, (∃ α > (0 : ℝ),
      Tendsto (fun M : ℕ => ((A ∩ Set.Icc 1 M).ncard : ℝ) / M) atTop (𝓝 α)) ∧
    ∃ M₀, ∀ M ≥ M₀, ∀ S ⊆ A ∩ Set.Icc 1 M, IsSidon S →
      (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ Set.Icc 1 M).ncard := by
  obtain ⟨A, -, hd, hb⟩ := exists_density_set_sidon_bound
  exact ⟨A, ⟨_, by norm_num, hd⟩, eventually_atTop.1 hb⟩

/-- The almost-sure form on the common infinite deletion space. -/
example : ∀ᵐ ω ∂infiniteDeletionLaw delta,
    Tendsto (fun M : ℕ => ((prefixSurvivors M ω).card : ℝ) / M) atTop (𝓝 q) ∧
    ∀ᶠ M : ℕ in atTop, ∀ S ⊆ prefixSurvivors M ω, IsSidon (S : Set ℕ) →
      (S.card : ℝ) < 93 / 100 * Real.sqrt (prefixSurvivors M ω).card :=
  ae_density_and_sidon_bound

/-- The exact density `q = 1 - delta`, from the row parameters. -/
example : q = 186757 / 216000 := by norm_num [q, delta]

/-- The exact positive slack `(93/100)² q - κ²`, from the row parameters. -/
example : (93 / 100 : ℝ) ^ 2 * q - kappa ^ 2 = 352382219 / 182250000000000 := by
  norm_num [q, kappa, gamma, delta]

example : 0 < (93 / 100 : ℝ) ^ 2 * q - kappa ^ 2 := by
  rw [slack_eq]; norm_num

/-- The survival indicators have mean `q`. -/
example : ∫ ω, keepBit 0 ω ∂infiniteDeletionLaw delta = 186757 / 216000 := by
  rw [integral_keepBit, q_eq]

/-- The prefix of the extracted set is the prefix survivor set of its mask, for every `M`. -/
example (ω : ℕ → Bool) (M : ℕ) :
    survivorSet ω ∩ Set.Icc 1 M = ↑((Icc 1 M).filter fun i => ω i = false) := by
  rw [survivorSet_inter_Icc, prefixSurvivors_eq_filter]

example (ω : ℕ → Bool) : survivorSet ω ∩ Set.Icc 1 0 = ∅ := by
  rw [survivorSet_inter_Icc]; simp [prefixSurvivors_eq_filter, host]

/-- info: 'ErdosSwarm.Erdos530Gap93.exists_density_set_sidon_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_density_set_sidon_bound

/-- info: 'ErdosSwarm.Erdos530Gap93.ae_density_and_sidon_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ae_density_and_sidon_bound

/-- info: 'ErdosSwarm.Erdos530Gap93.ae_tendsto_card_prefixSurvivors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ae_tendsto_card_prefixSurvivors

/-- info: 'ErdosSwarm.Erdos530Gap93.card_lt_of_not_containsSidon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_lt_of_not_containsSidon

/-- info: 'ErdosSwarm.Erdos530Gap93.keepBit_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keepBit_indep

/-- info: 'ErdosSwarm.Erdos530Gap93.integral_keepBit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integral_keepBit

/-- info: 'ErdosSwarm.Erdos530Gap93.slack_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slack_eq
