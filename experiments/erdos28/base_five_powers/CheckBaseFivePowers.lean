import ErdosSwarm

/-! Check the counts at powers of five: `R(5^k − 1) = 2^k` and `R(5^k) = 2`, and the
instances `R(0) = 1`, `R(124) = 8` and `R(125) = 2`. The concrete counts match a
brute-force count of ordered pairs with base-five digits in `{0, 1, 3}`. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows

example (k : ℕ) : sumRep (digitFamily 5 {0, 1, 3}) (5 ^ k - 1) = 2 ^ k :=
  sumRep_baseFive_five_pow_sub_one k

example (k : ℕ) : sumRep (digitFamily 5 {0, 1, 3}) (5 ^ k) = 2 :=
  sumRep_baseFive_five_pow k

/-- `R(0) = 1`: the case `k = 0` of `R(5^k − 1) = 2^k`. -/
theorem checkPowers_zero : sumRep (digitFamily 5 {0, 1, 3}) 0 = 1 := by
  simpa using sumRep_baseFive_five_pow_sub_one 0

/-- `R(124) = 8`: `124 = 5^3 − 1` has three digits `4`. -/
theorem checkPowers_124 : sumRep (digitFamily 5 {0, 1, 3}) 124 = 8 := by
  simpa using sumRep_baseFive_five_pow_sub_one 3

/-- `R(125) = 2`: `125 = 5^3`. -/
theorem checkPowers_125 : sumRep (digitFamily 5 {0, 1, 3}) 125 = 2 := by
  simpa using sumRep_baseFive_five_pow 3

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_five_pow_sub_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_five_pow_sub_one

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_five_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_five_pow

/-- info: 'checkPowers_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkPowers_zero

/-- info: 'checkPowers_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkPowers_124

/-- info: 'checkPowers_125' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkPowers_125
