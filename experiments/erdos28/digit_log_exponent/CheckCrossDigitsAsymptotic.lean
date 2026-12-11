import ErdosSwarm

/-! The two incoming carry states and the square-radix exponent limit. -/

open ErdosSwarm.Erdos28Windows Filter Finset
open scoped Topology

example (m : ℕ) : (crossCarryExceptions m).card ≤ 4 * m := card_crossCarryExceptions_le m

-- At 12 in radix 25, the residues for the two incoming carries are 12 and 11.
example : 12 ∉ crossCarryExceptions 5 ∧ (digitResiduePairs 25 (crossDigits 5) 12).card = 2 ∧
    (digitResiduePairs 25 (crossDigits 5) 11).card = 2 ∧ carryDigitCount 25 (crossDigits 5) 12 = 2 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · apply card_digitResiduePairs_crossDigits_eq_two (m := 5) <;> decide
  · apply card_digitResiduePairs_crossDigits_eq_two (m := 5) <;> decide
  · apply carryDigitCount_crossDigits_eq_two (m := 5) <;> decide

-- At 11, the incoming carry of one allows all five pairs of multiples summing to 10 modulo 25.
example : 11 ∈ crossCarryExceptions 5 ∧ (digitResiduePairs 25 (crossDigits 5) 11).card = 2 ∧
    (digitResiduePairs 25 (crossDigits 5) 10).card = 5 ∧ carryDigitCount 25 (crossDigits 5) 11 = 5 := by
  decide

example : carryDigitCount 25 (crossDigits 5) 0 = 5 := by decide

example {m : ℕ} (hm : 1 < m) :
    (1 - 1 / (m : ℝ) ^ 2) * Real.log 2 ≤
        digitLogExponent (m ^ 2) (crossDigits m) * Real.log ((m : ℝ) ^ 2) ∧
    digitLogExponent (m ^ 2) (crossDigits m) * Real.log ((m : ℝ) ^ 2) ≤
        Real.log 2 + 8 * (Real.log (2 * m) / m) :=
  ⟨log_two_mul_le_crossDigits_exponent hm, crossDigits_exponent_mul_log_le hm⟩

example : Tendsto (fun m : ℕ => digitLogExponent (m ^ 2) (crossDigits m) * Real.log ((m : ℝ) ^ 2))
    atTop (𝓝 (Real.log 2)) := tendsto_crossDigits_exponent_mul_log

/-- info: 'ErdosSwarm.Erdos28Windows.card_crossCarryExceptions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_crossCarryExceptions_le

/-- info: 'ErdosSwarm.Erdos28Windows.carryDigitCount_crossDigits_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms carryDigitCount_crossDigits_eq_two

/-- info: 'ErdosSwarm.Erdos28Windows.card_digitResiduePairs_crossDigits_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_digitResiduePairs_crossDigits_eq_two

/-- info: 'ErdosSwarm.Erdos28Windows.crossDigits_exponent_mul_log_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossDigits_exponent_mul_log_le

/-- info: 'ErdosSwarm.Erdos28Windows.tendsto_crossDigits_exponent_mul_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_crossDigits_exponent_mul_log
