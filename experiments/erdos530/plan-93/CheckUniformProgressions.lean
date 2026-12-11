import ErdosSwarm

/-!
# Checks for the 93/100 bound uniformly over polynomially large progressions

The first example restates the main theorem with each progression written as an image in the
natural numbers and the quantifiers in the order `∃ A, ∀ D, ∀ ε > 0, ∀ᶠ M, ∀ a d`, so one set
serves every exponent `D`. With `D = 0` only the starts `0, 1` and the step `1` are allowed.
With `D = 1` the start may move with `M` (the window `M+1, …, 2M`) and so may the step
(`M, 2M, …, M²`). With `D = 2` both move at once (`2M², 3M², …, (M+1)M²`). The finite examples
check two of these progressions at `M = 3`.
-/

open Filter MeasureTheory
open ErdosSwarm.Erdos530Gap93
open scoped Topology NNReal

example : ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧
    Tendsto (fun M : ℕ => ((A ∩ Set.Icc 1 M).ncard : ℝ) / M) atTop (𝓝 (186757 / 216000)) ∧
    ∀ D : ℕ, ∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ a d : ℕ, a ≤ M ^ D → 1 ≤ d → d ≤ M ^ D →
      |((A ∩ (fun i => a + d * i) '' Set.Icc 1 M).ncard : ℝ) / M - 186757 / 216000| < ε ∧
      ∀ S ⊆ A ∩ (fun i => a + d * i) '' Set.Icc 1 M, IsSidon S →
        (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ (fun i => a + d * i) '' Set.Icc 1 M).ncard :=
  exists_density_set_uniform_sidon_bound

example : ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ D : ℕ, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
    ∀ a d : ℕ, a ≤ M ^ D → 1 ≤ d → d ≤ M ^ D →
      |((survivorSet ω ∩ progressionPrefix a d M).ncard : ℝ) / M - 186757 / 216000| < ε ∧
      ∀ S ⊆ survivorSet ω ∩ progressionPrefix a d M, IsSidon S →
        (S.ncard : ℝ) < 93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a d M).ncard := by
  simpa only [q_eq] using ae_uniform_density_and_sidon_bound

/- One set, three exponents: `D = 0` on the shifted prefix `2, …, M+1`; `D = 1` on the window
`M+1, …, 2M` (moving start) and on `M, 2M, …, M²` (moving step); `D = 2` on
`2M², …, (M+1)M²` (both moving). -/
example : ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧ ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
    (|((A ∩ progressionPrefix 1 1 M).ncard : ℝ) / M - 186757 / 216000| < ε ∧
      ∀ S ⊆ A ∩ progressionPrefix 1 1 M, IsSidon S →
        (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ progressionPrefix 1 1 M).ncard) ∧
    (|((A ∩ progressionPrefix M 1 M).ncard : ℝ) / M - 186757 / 216000| < ε ∧
      ∀ S ⊆ A ∩ progressionPrefix M 1 M, IsSidon S →
        (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ progressionPrefix M 1 M).ncard) ∧
    (|((A ∩ progressionPrefix 0 M M).ncard : ℝ) / M - 186757 / 216000| < ε ∧
      ∀ S ⊆ A ∩ progressionPrefix 0 M M, IsSidon S →
        (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ progressionPrefix 0 M M).ncard) ∧
    (|((A ∩ progressionPrefix (M ^ 2) (M ^ 2) M).ncard : ℝ) / M - 186757 / 216000| < ε ∧
      ∀ S ⊆ A ∩ progressionPrefix (M ^ 2) (M ^ 2) M, IsSidon S →
        (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ progressionPrefix (M ^ 2) (M ^ 2) M).ncard) := by
  obtain ⟨A, hA1, -, hA⟩ := exists_density_set_uniform_sidon_bound
  refine ⟨A, hA1, fun ε hε => ?_⟩
  filter_upwards [hA 0 ε hε, hA 1 ε hε, hA 2 ε hε, eventually_ge_atTop 1] with M h0 h1 h2 hM
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
  exact ⟨h0 1 1 (by simp) le_rfl (by simp), h1 M 1 (by simp) le_rfl (by simpa using hM),
    h1 0 M (by simp) hM (by simp), h2 (M ^ 2) (M ^ 2) le_rfl hM2 le_rfl⟩

example : progressionPrefix 3 1 3 = {4, 5, 6} := by
  ext n
  constructor
  · rintro ⟨i, ⟨hlo, hhi⟩, rfl⟩
    interval_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩

example : progressionPrefix 0 3 3 = {3, 6, 9} := by
  ext n
  constructor
  · rintro ⟨i, ⟨hlo, hhi⟩, rfl⟩
    interval_cases i <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩

example (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (infiniteDeletionLaw delta).real
        {ω | t ≤ |((prefixSurvivors M ω).card : ℝ) - q * M|} ≤
      2 * Real.exp (-t ^ 2 / (2 * M * ((1 / 4 : ℝ≥0) : ℝ))) :=
  prob_card_deviation_le M ht

/-- info: 'ErdosSwarm.Erdos530Gap93.prob_card_deviation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_card_deviation_le

/-- info: 'ErdosSwarm.Erdos530Gap93.measure_allBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measure_allBad_le

/-- info: 'ErdosSwarm.Erdos530Gap93.ae_eventually_not_allBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_eventually_not_allBad

/-- info: 'ErdosSwarm.Erdos530Gap93.good_of_not_allBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms good_of_not_allBad

/-- info: 'ErdosSwarm.Erdos530Gap93.ae_uniform_density_and_sidon_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_uniform_density_and_sidon_bound

/-- info: 'ErdosSwarm.Erdos530Gap93.exists_density_set_uniform_sidon_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_density_set_uniform_sidon_bound
