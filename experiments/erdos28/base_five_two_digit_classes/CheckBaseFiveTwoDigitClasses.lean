import ErdosSwarm

/-! Check the two non-singleton two-digit carry classes `{3, 13, 18, 23}` and
`{4, 14, 15, 19, 24}` in every context (`k` low digits `u < 5^k`, high part `h`), the
doubling relations `R(18) = 2 R(3)` and `R(24) = 2 R(4)`, and the concrete instance
`R(192) = R(142)` (`k = 1`, `u = 2`, `h = 1`, blocks `13` and `3`). A brute-force count of
ordered pairs with base-five digits in `{0, 1, 3}` gives `R(142) = R(192) = 4`. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows

example {k u : ℕ} (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (13 + 25 * h)) =
        sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (3 + 25 * h)) ∧
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (18 + 25 * h)) =
        2 * sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (3 + 25 * h)) ∧
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (23 + 25 * h)) =
        2 * sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (3 + 25 * h)) :=
  sumRep_baseFive_twoDigit_class_three hu h

example {k u : ℕ} (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (14 + 25 * h)) =
        sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (4 + 25 * h)) ∧
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (15 + 25 * h)) =
        sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (4 + 25 * h)) ∧
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (19 + 25 * h)) =
        2 * sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (4 + 25 * h)) ∧
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (24 + 25 * h)) =
        2 * sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (4 + 25 * h)) :=
  sumRep_baseFive_twoDigit_class_four hu h

/-- `R(18) = 2 R(3)` in every context. -/
example {k u : ℕ} (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (18 + 25 * h)) =
      2 * sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (3 + 25 * h)) :=
  (sumRep_baseFive_twoDigit_class_three hu h).2.1

/-- `R(24) = 2 R(4)` in every context. -/
example {k u : ℕ} (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (24 + 25 * h)) =
      2 * sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (4 + 25 * h)) :=
  (sumRep_baseFive_twoDigit_class_four hu h).2.2.2

/-- The instance `k = 1`, `u = 2`, `h = 1` of `R(13) = R(3)`:
`2 + 5 (13 + 25) = 192` and `2 + 5 (3 + 25) = 142`. -/
theorem checkTwoDigitClasses_192_142 :
    sumRep (digitFamily 5 {0, 1, 3}) 192 = sumRep (digitFamily 5 {0, 1, 3}) 142 := by
  have h := (sumRep_baseFive_twoDigit_class_three (k := 1) (u := 2) (by decide) 1).1
  norm_num only at h
  exact h

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_twoDigit_class_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_twoDigit_class_three

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_twoDigit_class_four' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_twoDigit_class_four
