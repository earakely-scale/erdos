import ErdosSwarm

/-!
# Checks for frequencies of finite deletion words

The general statements use the mask coordinates directly. The two-bit examples check
the mixed word and the deletion probabilities zero and one. The empty word has frequency
one for every deletion probability.
-/

open Filter Finset MeasureTheory
open ErdosSwarm.Erdos530Gap93
open scoped Topology

example (p : unitInterval) :
    ∀ᵐ ω ∂infiniteDeletionLaw p, ∀ (m : ℕ) (w : Fin m → Bool),
      Tendsto (fun n : ℕ =>
        (((range n).filter fun j => ∀ i, ω (j * m + i.val + 1) = w i).card : ℝ) / n)
        atTop (𝓝 (∏ i, if w i then (p : ℝ) else 1 - p)) := by
  filter_upwards [ae_tendsto_deletionBlock_frequency p] with ω h
  intro m w
  simpa only [funext_iff, deletionBlock] using h m w

example (p : unitInterval) (h₀ : 0 < (p : ℝ)) (h₁ : (p : ℝ) < 1) :
    ∀ᵐ ω ∂infiniteDeletionLaw p, ∀ (m : ℕ), 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i, ω (s + i.val + 1) = w i :=
  ae_exists_deletionWord_after p h₀ h₁

example (p : unitInterval) :
    ∀ᵐ ω ∂infiniteDeletionLaw p,
      Tendsto (fun n : ℕ =>
        (((range n).filter fun j => deletionBlock 2 ω j = ![true, false]).card : ℝ) / n)
        atTop (𝓝 ((p : ℝ) * (1 - p))) := by
  filter_upwards [ae_tendsto_deletionBlock_frequency p] with ω h
  simpa [Fin.prod_univ_two] using h 2 ![true, false]

example : ∀ᵐ ω ∂infiniteDeletionLaw 0,
    Tendsto (fun n : ℕ =>
      (((range n).filter fun j => deletionBlock 2 ω j = fun _ => false).card : ℝ) / n)
      atTop (𝓝 1) := by
  filter_upwards [ae_tendsto_deletionBlock_frequency 0] with ω h
  simpa using h 2 (fun _ => false)

example : ∀ᵐ ω ∂infiniteDeletionLaw 1,
    Tendsto (fun n : ℕ =>
      (((range n).filter fun j => deletionBlock 2 ω j = fun _ => false).card : ℝ) / n)
      atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_deletionBlock_frequency 1] with ω h
  simpa using h 2 (fun _ => false)

example (p : unitInterval) (w : Fin 0 → Bool) :
    ∀ᵐ ω ∂infiniteDeletionLaw p,
      Tendsto (fun n : ℕ => (((range n).filter fun j => deletionBlock 0 ω j = w).card : ℝ) / n)
        atTop (𝓝 1) := by
  filter_upwards [ae_tendsto_deletionBlock_frequency p] with ω h
  simpa using h 0 w

/-- info: 'ErdosSwarm.Erdos530Gap93.measurePreserving_deletionBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measurePreserving_deletionBlock

/-- info: 'ErdosSwarm.Erdos530Gap93.ae_tendsto_deletionBlock_frequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_tendsto_deletionBlock_frequency

/-- info: 'ErdosSwarm.Erdos530Gap93.ae_exists_deletionWord_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_exists_deletionWord_after
