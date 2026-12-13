import ErdosSwarm

/-! The low-digit rules for the digits 0 and 1 of the base-five count
`R(n) = sumRep (digitFamily 5 {0, 1, 3}) n`, and the Pell counts at the base-five
repunits `(5 ^ k - 1) / 4 = 11…1₅`: `1, 2, 5, 12, 29, …`. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset
open ErdosSwarm.Erdos28BaseFiveIntervals (sumRep_baseFive_eq_foldl)

-- Low digit 0: `R(5m) = R(m)`.
example (m : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (5 * m) = sumRep (digitFamily 5 {0, 1, 3}) m :=
  sumRep_baseFive_five_mul m

-- Low digit 1 above a nonzero high part: `R(5m + 6) = 2R(m + 1) + R(m)`.
example (m : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (5 * m + 6) =
      2 * sumRep (digitFamily 5 {0, 1, 3}) (m + 1) + sumRep (digitFamily 5 {0, 1, 3}) m :=
  sumRep_baseFive_five_mul_add_six m

-- The Pell recurrence at the repunits.
example (k : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) ((5 ^ (k + 2) - 1) / 4) =
      2 * sumRep (digitFamily 5 {0, 1, 3}) ((5 ^ (k + 1) - 1) / 4) +
        sumRep (digitFamily 5 {0, 1, 3}) ((5 ^ k - 1) / 4) :=
  sumRep_baseFive_repunit_succ_succ k

-- The seeds `R(0) = 1` and `R(1) = 2`, by running the digits.
theorem R_zero : sumRep (digitFamily 5 {0, 1, 3}) 0 = 1 := by
  rw [sumRep_baseFive_eq_foldl]
  decide

theorem R_one : sumRep (digitFamily 5 {0, 1, 3}) 1 = 2 := by
  rw [sumRep_baseFive_eq_foldl]
  decide

-- `6 = 11₅`: `R(6) = 2 * 2 + 1 = 5`.
theorem R_six : sumRep (digitFamily 5 {0, 1, 3}) 6 = 5 := by
  have h : sumRep (digitFamily 5 {0, 1, 3}) 6 =
      2 * sumRep (digitFamily 5 {0, 1, 3}) 1 + sumRep (digitFamily 5 {0, 1, 3}) 0 :=
    sumRep_baseFive_repunit_succ_succ 0
  rw [h, R_one, R_zero]

-- `31 = 111₅`: `R(31) = 2 * 5 + 2 = 12`.
theorem R_thirty_one : sumRep (digitFamily 5 {0, 1, 3}) 31 = 12 := by
  have h : sumRep (digitFamily 5 {0, 1, 3}) 31 =
      2 * sumRep (digitFamily 5 {0, 1, 3}) 6 + sumRep (digitFamily 5 {0, 1, 3}) 1 :=
    sumRep_baseFive_repunit_succ_succ 1
  rw [h, R_six, R_one]

-- `156 = 1111₅`: `R(156) = 2 * 12 + 5 = 29`.
example : sumRep (digitFamily 5 {0, 1, 3}) 156 = 29 := by
  have h : sumRep (digitFamily 5 {0, 1, 3}) 156 =
      2 * sumRep (digitFamily 5 {0, 1, 3}) 31 + sumRep (digitFamily 5 {0, 1, 3}) 6 :=
    sumRep_baseFive_repunit_succ_succ 2
  rw [h, R_thirty_one, R_six]

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_five_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_five_mul

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_five_mul_add_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_five_mul_add_six

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_repunit_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_repunit_succ_succ
