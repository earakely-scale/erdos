import ErdosSwarm

/-!
# Checks for the 93/100 bound along arithmetic progressions

The existence check writes the progressions as images in the ambient natural numbers.
The same set supplies both the ordinary density and the bound on the progression
`5, 8, 11, …`. The finite examples check its endpoints and the deletion of its middle site.
-/

open Filter MeasureTheory
open ErdosSwarm.Erdos530Gap93
open scoped Topology

example : ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧ ∀ a d : ℕ, 0 < d →
    Tendsto (fun M : ℕ =>
      ((A ∩ (fun i => a + d * i) '' Set.Icc 1 M).ncard : ℝ) / M) atTop (𝓝 (186757 / 216000)) ∧
    ∀ᶠ M : ℕ in atTop, ∀ S ⊆ A ∩ (fun i => a + d * i) '' Set.Icc 1 M, IsSidon S →
      (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ (fun i => a + d * i) '' Set.Icc 1 M).ncard :=
  exists_density_set_sidon_bound_on_progressions

example : ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ a d : ℕ, 0 < d →
    Tendsto (fun M : ℕ => ((survivorSet ω ∩ progressionPrefix a d M).ncard : ℝ) / M)
      atTop (𝓝 (186757 / 216000)) ∧
    ∀ᶠ M : ℕ in atTop, ∀ S ⊆ survivorSet ω ∩ progressionPrefix a d M, IsSidon S →
      (S.ncard : ℝ) < 93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a d M).ncard := by
  simpa only [q_eq] using ae_density_and_sidon_bound_on_progressions

example : ∃ A : Set ℕ,
    Tendsto (fun M : ℕ => ((A ∩ Set.Icc 1 M).ncard : ℝ) / M) atTop (𝓝 (186757 / 216000)) ∧
    ∃ M₀, ∀ M ≥ M₀, ∀ S ⊆ A ∩ progressionPrefix 2 3 M, IsSidon S →
      (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ progressionPrefix 2 3 M).ncard := by
  obtain ⟨A, _, hA⟩ := exists_density_set_sidon_bound_on_progressions
  refine ⟨A, ?_, eventually_atTop.1 (hA 2 3 (by decide)).2⟩
  simpa [progressionPrefix] using (hA 0 1 (by decide)).1

example (a d : ℕ) : progressionPrefix a d 0 = ∅ := by simp [progressionPrefix]

private theorem progression_two_three_three : progressionPrefix 2 3 3 = {5, 8, 11} := by
  ext n
  constructor
  · rintro ⟨i, ⟨hlo, hhi⟩, rfl⟩
    interval_cases i <;> decide
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩

example : survivorSet (fun x => decide (x = 8)) ∩ progressionPrefix 2 3 3 = {5, 11} := by
  rw [progression_two_three_three]
  ext n
  simp [survivorSet]
  omega

example (p : unitInterval) {f : ℕ → ℕ} (hf : Function.Injective f) :
    (infiniteDeletionLaw p).map (fun ω : ℕ → Bool => ω ∘ f) = infiniteDeletionLaw p :=
  (measurePreserving_infiniteDeletionLaw_comp p hf).map_eq

example : ∀ p ∈ ({0, 1} : Set unitInterval),
    MeasurePreserving (fun ω : ℕ → Bool => fun i => ω (2 * i + 1))
      (infiniteDeletionLaw p) (infiniteDeletionLaw p) := by
  intro p _
  exact measurePreserving_infiniteDeletionLaw_comp p (f := fun i => 2 * i + 1)
    (fun _ _ h => by dsimp at h; omega)

/-- info: 'ErdosSwarm.Erdos530Gap93.measurePreserving_infiniteDeletionLaw_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measurePreserving_infiniteDeletionLaw_comp

/-- info: 'ErdosSwarm.Erdos530Gap93.survivorSet_inter_progressionPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms survivorSet_inter_progressionPrefix

/-- info: 'ErdosSwarm.Erdos530Gap93.sidon_bound_affine_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sidon_bound_affine_image

/-- info: 'ErdosSwarm.Erdos530Gap93.ae_density_and_sidon_bound_on_progressions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_density_and_sidon_bound_on_progressions

/-- info: 'ErdosSwarm.Erdos530Gap93.exists_density_set_sidon_bound_on_progressions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_density_set_sidon_bound_on_progressions
