import ErdosSwarm

/-!
# Checks for simultaneous Sidon exclusion on Bernoulli prefixes

The boundary example simplifies the square root at the first allowed cutoff.
The restrictions include nonconsecutive indices and the empty set. At the two endpoint
probabilities the entire mask is deterministic.
-/

open Filter Finset MeasureTheory ProbabilityTheory
open ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93

example (p : unitInterval) (Ω : Finset ℕ) :
    (infiniteDeletionLaw p).map (fun ω : ℕ → Bool => Ω.restrict ω) = deletionLaw Ω p :=
  infiniteDeletionLaw_map_restrict p Ω

example (p : unitInterval) :
    (infiniteDeletionLaw p).map (fun ω : ℕ → Bool => ({0, 2, 7} : Finset ℕ).restrict ω) =
      deletionLaw {0, 2, 7} p := infiniteDeletionLaw_map_restrict _ _

example (p : unitInterval) :
    (infiniteDeletionLaw p).map (fun ω : ℕ → Bool => (∅ : Finset ℕ).restrict ω) =
      deletionLaw ∅ p := infiniteDeletionLaw_map_restrict _ _

example : infiniteDeletionLaw 0 = Measure.dirac (fun _ : ℕ => false) := by
  simp [infiniteDeletionLaw, bernoulliMeasure_zero]

example : infiniteDeletionLaw 1 = Measure.dirac (fun _ : ℕ => true) := by
  simp [infiniteDeletionLaw, bernoulliMeasure_one]

example (M : ℕ) : prefixSurvivors M (fun _ => false) = host M := by
  simp [prefixSurvivors_eq_filter]

example (M : ℕ) : prefixSurvivors M (fun _ => true) = ∅ := by
  simp [prefixSurvivors_eq_filter]

example (ω : ℕ → Bool) : prefixSurvivors 0 ω = ∅ := by
  simp [prefixSurvivors_eq_filter, host]

example (ω : ℕ → Bool) {L M : ℕ} (hLM : L ≤ M) :
    prefixSurvivors L ω = (prefixSurvivors M ω).filter fun i => i ≤ L := by
  ext i
  simp only [prefixSurvivors_eq_filter, host, mem_filter, mem_Icc]
  grind

example (p : unitInterval) :
    (infiniteDeletionLaw p).real {ω | prefixSurvivors 2 ω = {2}} = (1 - (p : ℝ)) * p := by
  change (infiniteDeletionLaw p).real ((host 2).restrict ⁻¹'
    {ω | host 2 \ deleted (host 2) ω = {2}}) = _
  rw [← map_measureReal_apply (measurable_restrict _) (Set.toFinite _).measurableSet,
    infiniteDeletionLaw_map_restrict]
  have h := ErdosSwarm.Erdos530Gap78.prob_retained_eq (Ω := host 2) (U := host 2)
    (S := {2}) (Finset.Subset.refl _) (by decide) p
  simpa [show (host 2).card = 2 by decide] using h

example (L : ℕ) (hL : 2 ^ 332 ≤ L) :
    (infiniteDeletionLaw delta).real
      {ω | ∃ M ≥ L, ∃ S ⊆ (Icc 1 M).filter (fun i => ω i = false),
        IsSidon (S : Set ℕ) ∧ S.card = target M} ≤
      Real.exp (-Real.sqrt L / (2 * 10 ^ 10)) / L := by
  simpa only [containsSidon, prefixSurvivors_eq_filter, host] using prefix_target_tail_le hL

example :
    (infiniteDeletionLaw delta).real
      {ω | ∃ M ≥ 2 ^ 332, containsSidon (prefixSurvivors M ω) (target M)} ≤
      Real.exp (-((2 : ℝ) ^ 166) / (2 * 10 ^ 10)) / (2 : ℝ) ^ 332 := by
  have hs : Real.sqrt ((2 ^ 332 : ℕ) : ℝ) = (2 : ℝ) ^ 166 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show 332 = 166 * 2 from rfl, pow_mul,
      Real.sqrt_sq (by positivity)]
  have hb := prefix_target_tail_le (L := 2 ^ 332) le_rfl
  rw [hs] at hb
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb

example : ∀ᵐ ω ∂infiniteDeletionLaw delta, ∃ L, ∀ M ≥ L,
    ¬containsSidon (prefixSurvivors M ω) (target M) := by
  filter_upwards [ae_eventually_no_target] with ω hω
  exact eventually_atTop.1 hω

/-- info: 'ErdosSwarm.Erdos530Gap93.infiniteDeletionLaw_map_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms infiniteDeletionLaw_map_restrict

/-- info: 'ErdosSwarm.Erdos530Gap93.prefixSurvivors_eq_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefixSurvivors_eq_filter

/-- info: 'ErdosSwarm.Erdos530Gap93.prefix_target_prob_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_target_prob_lt

/-- info: 'ErdosSwarm.Erdos530Gap93.prefix_target_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_target_tail_le

/-- info: 'ErdosSwarm.Erdos530Gap93.ae_eventually_no_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ae_eventually_no_target
