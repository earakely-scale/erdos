import ErdosSwarm

/-!
# Checks for the base-five suffix expansion

The indicator of zero overflow distinguishes the two reset digits from the three
suffix digits. The zero-overflow counts are one, four and eighteen at lengths
zero, one and two.
-/

open ErdosSwarm.Erdos28Windows Filter Finset
open scoped Topology

namespace Erdos28BaseFiveRenewalCheck

example {f : ℕ × ℕ → ℝ} (h : ∀ c a b : ℕ, 0 < c → f (c * a, c * b) = f (a, b)) (k : ℕ) :
    (∑ n ∈ range (5 ^ k), f (baseFivePair k n)) / (5 : ℝ) ^ k =
      ((baseFiveSuffixOp^[k]) f) (1, 0) +
      (2 / 5) * ∑ j ∈ range k, ((baseFiveSuffixOp^[j]) f) (1, 0) :=
  baseFiveCarryMean_eq_suffix h k

example (f : ℕ × ℕ → ℝ) : baseFiveSuffixTerm f 0 = f (1, 0) := rfl

example {f : ℕ × ℕ → ℝ} (h : BaseFiveScaleInvariant f) :
    baseFiveCarryMean f 0 = f (1, 0) := by
  simpa [baseFiveSuffixTerm] using baseFiveCarryMean_eq_suffix h 0

example (f : ℕ × ℕ → ℝ) : baseFiveSuffixTerm f 1 = (f (1, 0) + f (2, 1) + f (1, 0)) / 5 := by
  simp [baseFiveSuffixTerm, baseFiveSuffixOp, sum_range_succ, baseFiveStep]

example {f : ℕ × ℕ → ℝ} {L U : ℝ} (h : BaseFiveScaleInvariant f)
    (b : ∀ p : ℕ × ℕ, 0 < p.1 → f p ∈ Set.Icc L U) :
    Tendsto (fun k => (∑ n ∈ range (5 ^ k), f (baseFivePair k n)) / (5 : ℝ) ^ k)
      atTop (𝓝 ((2 / 5) * ∑' j, ((baseFiveSuffixOp^[j]) f) (1, 0))) :=
  tendsto_baseFiveCarryMean h b

example {f : ℕ × ℕ → ℝ} {L U : ℝ} (b : ∀ p : ℕ × ℕ, 0 < p.1 → f p ∈ Set.Icc L U) (m : ℕ) :
    (2 / 5) * ∑' j, baseFiveSuffixTerm f j ∈ Set.Icc
      ((2 / 5) * ∑ j ∈ range m, baseFiveSuffixTerm f j + (3 / 5 : ℝ) ^ m * L)
      ((2 / 5) * ∑ j ∈ range m, baseFiveSuffixTerm f j + (3 / 5 : ℝ) ^ m * U) :=
  baseFiveSuffixSeries_mem b m

private theorem constant_suffix (c : ℝ) (j : ℕ) :
    baseFiveSuffixTerm (fun _ => c) j = (3 / 5 : ℝ) ^ j * c := by
  have h := baseFiveSuffixTerm_mem (f := fun _ => c) (L := c) (U := c)
    (fun _ _ => ⟨le_rfl, le_rfl⟩) j
  exact le_antisymm h.2 h.1

example (c : ℝ) (k : ℕ) :
    (3 / 5 : ℝ) ^ k * c + (2 / 5) * (∑ j ∈ range k, (3 / 5 : ℝ) ^ j * c) = c := by
  have h : BaseFiveScaleInvariant (fun _ => c) := fun _ _ _ _ => rfl
  simpa [baseFiveCarryMean, constant_suffix] using (baseFiveCarryMean_eq_suffix h k).symm

example (c : ℝ) : (2 / 5) * ∑' j, baseFiveSuffixTerm (fun _ => c) j = c := by
  have h := baseFiveSuffixSeries_mem (f := fun _ => c) (L := c) (U := c)
    (fun _ _ => ⟨le_rfl, le_rfl⟩) 0
  simpa using le_antisymm h.2 h.1

private def zeroOverflow (p : ℕ × ℕ) : ℝ := if p.2 = 0 then 1 else 0

private theorem zeroOverflow_invariant : BaseFiveScaleInvariant zeroOverflow := by
  intro c a b hc
  simp [zeroOverflow, Nat.ne_of_gt hc]

private noncomputable def pureCount (k : ℕ) : ℕ :=
  ((range (5 ^ k)).filter (fun n => (baseFivePair k n).2 = 0)).card

private theorem pureCount_eq_mean (k : ℕ) :
    (pureCount k : ℝ) = baseFiveCarryMean zeroOverflow k * (5 : ℝ) ^ k := by
  simp [baseFiveCarryMean, zeroOverflow, pureCount]

example : pureCount 0 = 1 ∧ pureCount 1 = 4 ∧ pureCount 2 = 18 := by
  have h (k : ℕ) : (pureCount k : ℝ) = (baseFiveSuffixTerm zeroOverflow k +
      (2 / 5) * ∑ j ∈ range k, baseFiveSuffixTerm zeroOverflow j) * (5 : ℝ) ^ k := by
    rw [pureCount_eq_mean, baseFiveCarryMean_eq_suffix zeroOverflow_invariant]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have step (F : ℕ × ℕ → ℝ) (p : ℕ × ℕ) : baseFiveSuffixOp F p =
      (F (baseFiveStep 0 p) + F (baseFiveStep 1 p) + F (baseFiveStep 2 p)) / 5 := by
    simp [baseFiveSuffixOp, sum_range_succ]
  have t0 : baseFiveSuffixTerm zeroOverflow 0 = 1 := rfl
  have t1 : baseFiveSuffixTerm zeroOverflow 1 = 2 / 5 := by
    norm_num [baseFiveSuffixTerm, step, baseFiveStep, zeroOverflow]
  have t2 : baseFiveSuffixTerm zeroOverflow 2 = 4 / 25 := by
    norm_num [baseFiveSuffixTerm, Function.iterate_succ_apply, step, baseFiveStep, zeroOverflow]
  norm_num [sum_range_succ, t0, t1, t2] at h0 h1 h2
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

end Erdos28BaseFiveRenewalCheck

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveCarryMean_eq_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28Windows.baseFiveCarryMean_eq_suffix

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveSuffixTerm_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28Windows.baseFiveSuffixTerm_mem

/-- info: 'ErdosSwarm.Erdos28Windows.summable_baseFiveSuffixTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28Windows.summable_baseFiveSuffixTerm

/-- info: 'ErdosSwarm.Erdos28Windows.tendsto_baseFiveCarryMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28Windows.tendsto_baseFiveCarryMean

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveSuffixSeries_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos28Windows.baseFiveSuffixSeries_mem
