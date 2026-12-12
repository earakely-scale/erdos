import ErdosSwarm

/-! Checks for convergence of the finite carry brackets, including the cyclic predecessor at zero. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Filter Finset
open scoped Topology

section

variable {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q)
  (hcover : ∀ r < q, ∃ x ∈ D, ∃ y ∈ D, x + y = r)

example :
    Tendsto (fun b : ℕ =>
      (∑ r ∈ range (q ^ b), Real.log (carryDigitCount (q ^ b) (digitBlock q D b) r)) /
        (((q ^ b : ℕ) : ℝ) * Real.log (q ^ b : ℕ))) atTop (𝓝 (digitLogExponent q D)) :=
  tendsto_digitCarryLogUpper hq hD hcover

example :
    Tendsto (fun b : ℕ =>
      (∑ r ∈ range (q ^ b), Real.log (carryDigitCount (q ^ b) (digitBlock q D b) r)) /
        (((q ^ b : ℕ) : ℝ) * Real.log (q ^ b : ℕ)) -
          digitBlockLogMean q D b / ((b : ℝ) * Real.log q)) atTop (𝓝 0) :=
  tendsto_digitCarryLogUpper_sub_blockMean hq hD hcover

example {ε : ℝ} (hε : 0 < ε) :
    ∃ b ≥ 1, digitBlockLogMean q D b / ((b : ℝ) * Real.log q) ≤ digitLogExponent q D ∧
      digitLogExponent q D ≤ digitCarryLogUpper q D b ∧
      digitCarryLogUpper q D b - digitBlockLogMean q D b / ((b : ℝ) * Real.log q) < ε :=
  exists_digitCarryLogUpper_bracket hq hD hcover hε

end

-- In base five, the incoming carry at zero selects residue four. Its two pairs are
-- (1,3) and (3,1), while the only pair at residue zero is (0,0).
example : (digitResiduePairs 5 {0, 1, 3} 0).card = 1 ∧
    (digitResiduePairs 5 {0, 1, 3} 4).card = 2 ∧ carryDigitCount 5 {0, 1, 3} 0 = 2 := by
  decide

example : carryDigitCount 5 {0, 1, 3} 0 ≤
    max (sumRep (digitFamily 5 {0, 1, 3}) 5) (sumRep (digitFamily 5 {0, 1, 3}) 9) :=
  carryDigitCount_le_max_sumRep (q := 5) (D := {0, 1, 3}) (by decide) (by decide)
    (by decide) (r := 0) (by decide)

-- Taking logarithms gives the two numerators of the one-digit bracket.
example : (∏ r ∈ range 5, cnt (digitBlock 5 {0, 1, 3} 1) r) = 8 ∧
    (∏ r ∈ range 5, carryDigitCount 5 (digitBlock 5 {0, 1, 3} 1) r) = 72 := by
  decide

/-- info: 'ErdosSwarm.Erdos28Windows.carryDigitCount_le_max_sumRep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms carryDigitCount_le_max_sumRep

/-- info: 'ErdosSwarm.Erdos28Windows.tendsto_digitCarryLogUpper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_digitCarryLogUpper

/-- info: 'ErdosSwarm.Erdos28Windows.tendsto_digitCarryLogUpper_sub_blockMean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_digitCarryLogUpper_sub_blockMean

/-- info: 'ErdosSwarm.Erdos28Windows.exists_digitCarryLogUpper_bracket' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_digitCarryLogUpper_bracket
