import ErdosSwarm

/-! Boundary cases for the cyclic carry recurrence and the strict alphabet-size bound. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

-- The empty low word has a single pair and no outgoing carry.
example {q r : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (hr : r < q) :
    digitBlockResidueCount q D 1 r = (digitResiduePairs q D r).card := by
  have h := digitBlockResidueCount_succ hD (k := 0) (n := 0) (by simp) hr
  have h0 : sumRep (digitBlock q D 0 : Set ℕ) 0 = 1 := by rw [← cnt_eq_sumRep]; rfl
  have h1 : sumRep (digitBlock q D 0 : Set ℕ) 1 = 0 := by rw [← cnt_eq_sumRep]; rfl
  simpa only [pow_zero, zero_add, one_mul, add_zero, h0, h1, zero_mul] using h

-- At low residue 1 the two pairs summing to 1 and the one pair summing to 6
-- use high residues 0 and 4. Their combined count is 2 · 1 + 1 · 2.
example : digitBlockResidueCount 5 {0, 1, 3} 2 1 = 4 := by
  have h := digitBlockResidueCount_succ (q := 5) (D := {0, 1, 3}) (k := 1)
    (r := 0) (n := 1) (by decide) (by decide) (by decide)
  simp only [← cnt_eq_sumRep] at h
  exact h.trans (by decide)

example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) :
    digitLogExponent q D = (2 * Real.log D.card - Real.log q) / Real.log q ↔ D = range q :=
  digitLogExponent_eq_card_iff hq hD hcover

-- A proper alphabet without carries.
example : digitLogExponent 3 {0, 1} < (2 * Real.log 2 - Real.log 3) / Real.log 3 := by
  simpa only [show ({0, 1} : Finset ℕ).card = 2 by decide, Nat.cast_ofNat] using
    digitLogExponent_lt_card (q := 3) (D := {0, 1}) (by decide) (by decide) (by decide) (by decide)

-- A proper alphabet with a carry. The same positive deficit works for all lengths.
example : ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, digitBlockLogMean 5 {0, 1, 3} k ≤
    (k : ℝ) * (2 * Real.log 3 - Real.log 5 - δ) := by
  simpa only [show ({0, 1, 3} : Finset ℕ).card = 3 by decide, Nat.cast_ofNat] using
    exists_digitBlockLogMean_card_gap (q := 5) (D := {0, 1, 3})
      (by decide) (by decide) (by decide) (by decide)

example {q : ℕ} (hq : 1 < q) :
    digitLogExponent q (range q) = (2 * Real.log (range q).card - Real.log q) / Real.log q := by
  apply (digitLogExponent_eq_card_iff hq Subset.rfl ?_).2 rfl
  exact fun r hr => ⟨r, mem_range.mpr hr, 0, mem_range.mpr (by omega), Nat.add_zero _⟩

/-- info: 'ErdosSwarm.Erdos28Windows.digitBlockResidueCount_succ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitBlockResidueCount_succ

/-- info: 'ErdosSwarm.Erdos28Windows.exists_digitBlockLogMean_card_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_digitBlockLogMean_card_gap

/-- info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_lt_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitLogExponent_lt_card

/-- info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_eq_card_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitLogExponent_eq_card_iff
