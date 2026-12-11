import ErdosSwarm

/-! Regrouping invariance and finite carry brackets for the typical digit exponent. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

-- The general statements, with only the stated hypotheses.
example {q b : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ d ∈ D, a + d = r) (hb : 1 ≤ b) :
    digitLogExponent (q ^ b) (digitBlock q D b) = digitLogExponent q D :=
  digitLogExponent_regroup hq hD hcover hb

example {q b : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ d ∈ D, a + d = r) (hb : 1 ≤ b) :
    digitBlockLogMean q D b / ((b : ℝ) * Real.log q) ≤ digitLogExponent q D ∧
      digitLogExponent q D ≤
        (∑ r ∈ range (q ^ b), Real.log (carryDigitCount (q ^ b) (digitBlock q D b) r)) /
          (((q ^ b : ℕ) : ℝ) * Real.log ↑(q ^ b)) :=
  (digitBlockLogMean_div_le_digitLogExponent_le_carry hq hD hcover hb).2

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (k : ℕ) :
    digitBlockLogMean q D k ≤ k * ((∑ r ∈ range q, Real.log (carryDigitCount q D r)) / q) :=
  digitBlockLogMean_le_carry hq hD hcover k

-- Radix four with the carrying digits `{0, 1, 2}` (`2 + 2 = 4`). At `b = 1` the block is the
-- alphabet itself, with carry-state counts `c = (2, 2, 3, 3)`.
private theorem cover_four : ∀ r < 4, ∃ a ∈ ({0, 1, 2} : Finset ℕ), ∃ d ∈ ({0, 1, 2} : Finset ℕ),
    a + d = r := by decide

example : digitBlock 4 {0, 1, 2} 1 = {0, 1, 2} := by decide

private theorem four_block_counts :
    carryDigitCount 4 (digitBlock 4 {0, 1, 2} 1) 0 = 2 ∧
      carryDigitCount 4 (digitBlock 4 {0, 1, 2} 1) 1 = 2 ∧
      carryDigitCount 4 (digitBlock 4 {0, 1, 2} 1) 2 = 3 ∧
      carryDigitCount 4 (digitBlock 4 {0, 1, 2} 1) 3 = 3 := by
  decide

private theorem four_endpoint :
    (∑ r ∈ range (4 ^ 1), Real.log (carryDigitCount (4 ^ 1) (digitBlock 4 {0, 1, 2} 1) r)) /
      (((4 ^ 1 : ℕ) : ℝ) * Real.log ↑(4 ^ 1 : ℕ)) = Real.log 6 / Real.log 16 := by
  simp only [pow_one, sum_range_succ, sum_range_zero, four_block_counts.1, four_block_counts.2.1,
    four_block_counts.2.2.1, four_block_counts.2.2.2, Nat.cast_ofNat, zero_add]
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h16 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  have h4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [h6, h16]
  field_simp
  ring

example : ∃ a ∈ ({0, 1, 2} : Finset ℕ), ∃ d ∈ ({0, 1, 2} : Finset ℕ), 4 ≤ a + d := by decide

-- `b = 1`: the bracket `L(1) / log 4 ≤ τ ≤ (2 log 2 + 2 log 3) / (4 log 4) = log 6 / log 16`.
example : digitBlockLogMean 4 {0, 1, 2} 1 / ((1 : ℝ) * Real.log 4) ≤
      digitLogExponent 4 {0, 1, 2} ∧
    digitLogExponent 4 {0, 1, 2} ≤ Real.log 6 / Real.log 16 := by
  obtain ⟨-, hlo, hhi⟩ := digitBlockLogMean_div_le_digitLogExponent_le_carry (q := 4)
    (D := {0, 1, 2}) (b := 1) (by decide) (by decide) cover_four (by decide)
  exact ⟨by exact_mod_cast hlo, hhi.trans_eq four_endpoint⟩

-- `b = 2` for the carrying alphabet: radix `16` with the 9 two-digit words.
example : digitLogExponent (4 ^ 2) (digitBlock 4 {0, 1, 2} 2) = digitLogExponent 4 {0, 1, 2} :=
  digitLogExponent_regroup (by decide) (by decide) cover_four (by decide)

example : digitBlock 4 {0, 1, 2} 2 = {0, 1, 2, 4, 5, 6, 8, 9, 10} := by decide

-- Binary digits `{0, 1}` at `b = 2`: the block is all of `range 4`, every carry-state count
-- is `4`, and the upper endpoint is `4 log 4 / (4 log 4) = 1`.
private theorem cover_two : ∀ r < 2, ∃ a ∈ ({0, 1} : Finset ℕ), ∃ d ∈ ({0, 1} : Finset ℕ),
    a + d = r := by decide

example : digitBlock 2 {0, 1} 2 = {0, 1, 2, 3} := by decide

private theorem binary_block_counts : ∀ r < 4, carryDigitCount (2 ^ 2) (digitBlock 2 {0, 1} 2) r = 4 := by
  decide

private theorem binary_endpoint :
    (∑ r ∈ range (2 ^ 2), Real.log (carryDigitCount (2 ^ 2) (digitBlock 2 {0, 1} 2) r)) /
      (((2 ^ 2 : ℕ) : ℝ) * Real.log ↑(2 ^ 2 : ℕ)) = 1 := by
  rw [sum_congr rfl fun r hr => by rw [binary_block_counts r (mem_range.mp hr)]]
  have hlog : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  norm_num [hlog]

example : digitLogExponent (2 ^ 2) (digitBlock 2 {0, 1} 2) = digitLogExponent 2 {0, 1} ∧
    digitBlockLogMean 2 {0, 1} 2 / ((2 : ℝ) * Real.log 2) ≤ digitLogExponent 2 {0, 1} ∧
    digitLogExponent 2 {0, 1} ≤ 1 := by
  obtain ⟨h, hlo, hhi⟩ := digitBlockLogMean_div_le_digitLogExponent_le_carry (q := 2)
    (D := {0, 1}) (b := 2) (by decide) (by decide) cover_two (by decide)
  exact ⟨h, by exact_mod_cast hlo, hhi.trans_eq binary_endpoint⟩

/-- info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_regroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitLogExponent_regroup

/-- info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_le_carry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitLogExponent_le_carry

/-- info: 'ErdosSwarm.Erdos28Windows.digitBlockLogMean_div_le_digitLogExponent_le_carry' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitBlockLogMean_div_le_digitLogExponent_le_carry
