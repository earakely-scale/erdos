import ErdosSwarm

/-! Checks for the alphabet-size bound and the exponent-one classification in Erdős #28. -/

open ErdosSwarm.Erdos28Windows Finset

section

variable {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
  (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)

example (k : ℕ) : digitBlockLogMean q D k ≤ (k : ℝ) * (2 * Real.log D.card - Real.log q) :=
  digitBlockLogMean_le_card hq hD hcover k

example : digitBlockLogMean q D 0 = 0 := by
  apply le_antisymm
  · simpa only [Nat.cast_zero, zero_mul] using digitBlockLogMean_le_card hq hD hcover 0
  · simp only [digitBlockLogMean, pow_zero, div_one, sum_range_one]
    exact Real.log_nonneg (by exact_mod_cast
      Nat.one_le_two_pow.trans (two_pow_onesCount_le_sumRep hq hD hcover 0))

example : Real.log 2 / ((q : ℝ) * Real.log q) ≤ digitLogExponent q D :=
  log_two_div_le_digitLogExponent hq hD hcover

example : 0 < digitLogExponent q D ∧
    digitLogExponent q D ≤ (2 * Real.log D.card - Real.log q) / Real.log q :=
  ⟨digitLogExponent_pos hq hD hcover, digitLogExponent_le_card hq hD hcover⟩

example : digitLogExponent q D = 1 ↔ D = range q := digitLogExponent_eq_one_iff hq hD hcover

end

example : digitLogExponent 2 {0, 1} = 1 := by
  rw [show ({0, 1} : Finset ℕ) = range 2 by decide]
  exact digitLogExponent_range (by decide)

example : 0 < digitLogExponent 3 {0, 1} ∧ digitLogExponent 3 {0, 1} < 1 := by
  have hq : 1 < 3 := by decide
  have hD : ({0, 1} : Finset ℕ) ⊆ range 3 := by decide
  have hc : ∀ r < 3, ∃ a ∈ ({0, 1} : Finset ℕ), ∃ b ∈ ({0, 1} : Finset ℕ), a + b = r := by
    decide
  refine ⟨digitLogExponent_pos hq hD hc, (digitLogExponent_mem_Icc _ hq).2.lt_of_ne ?_⟩
  exact (digitLogExponent_eq_one_iff hq hD hc).not.mpr (by decide)

-- The seven digits in radix nineteen produce carries.
example : digitLogExponent 19 digits19 ≤ (2 * Real.log 7 - Real.log 19) / Real.log 19 ∧
    digitLogExponent 19 digits19 < 1 / 3 := by
  refine ⟨?_, digits19_digitLogExponent_lt_one_third⟩
  simpa only [digits19_card, Nat.cast_ofNat] using
    digitLogExponent_le_card (by decide) digits19_subset digits19_cover

/-- info: 'ErdosSwarm.Erdos28Windows.digitBlockLogMean_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitBlockLogMean_le_card

/-- info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitLogExponent_le_card

/-- info: 'ErdosSwarm.Erdos28Windows.log_two_div_le_digitLogExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_two_div_le_digitLogExponent

/-- info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitLogExponent_pos

/-- info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitLogExponent_range

/-- info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitLogExponent_eq_one_iff

/-- info: 'ErdosSwarm.Erdos28Windows.digits19_digitLogExponent_lt_one_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digits19_digitLogExponent_lt_one_third
