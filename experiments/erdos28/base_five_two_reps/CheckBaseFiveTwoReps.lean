import ErdosSwarm

/-! Check the targets with exactly two representations: `R(n) = 2` exactly when either one
base-five digit of `n` is `3` or `4` and all the others are `0` or `2`, or the leading digit
is `1` and all the others are `0` or `2`. Instances: `7 = 12₅` (leading `1`) and `17 = 32₅`
(one `3`) give `R = 2`, while `6 = 11₅` has a non-leading `1`, so `R(6) ≠ 2` (a brute-force
count gives `R(6) = 5`: `0 + 6`, `6 + 0`, `1 + 5`, `5 + 1`, `3 + 3`). Also `R(n) % 4 ≠ 3`,
so `R(n) ≠ 3` for every `n`. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows

example (n : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) n = 2 ↔ TwoRepWord (Nat.digits 5 n) :=
  sumRep_baseFive_eq_two_iff n

example (n : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) n = 2 ↔
      (∃ l₁ d l₂, Nat.digits 5 n = l₁ ++ d :: l₂ ∧ (d = 3 ∨ d = 4) ∧
          ∀ r ∈ l₁ ++ l₂, r = 0 ∨ r = 2) ∨
        (∃ l, Nat.digits 5 n = l ++ [1] ∧ ∀ r ∈ l, r = 0 ∨ r = 2) :=
  sumRep_baseFive_eq_two_iff' n

/-- `R(7) = 2`: `7 = 12₅`, leading digit `1`. -/
theorem checkTwoReps_7 : sumRep (digitFamily 5 {0, 1, 3}) 7 = 2 := by
  rw [sumRep_baseFive_eq_two_iff']
  exact Or.inr ⟨[2], by norm_num, by simp⟩

/-- `R(17) = 2`: `17 = 32₅`, one digit `3`. -/
theorem checkTwoReps_17 : sumRep (digitFamily 5 {0, 1, 3}) 17 = 2 := by
  rw [sumRep_baseFive_eq_two_iff']
  exact Or.inl ⟨[2], 3, [], by norm_num, by simp, by simp⟩

/-- `R(6) ≠ 2`: `6 = 11₅` has a `1` below the leading digit. -/
theorem checkTwoReps_6 : sumRep (digitFamily 5 {0, 1, 3}) 6 ≠ 2 := by
  rw [Ne, sumRep_baseFive_eq_two_iff, show Nat.digits 5 6 = [1, 1] by norm_num,
    twoRepWord_cons_one]
  simp

example (n : ℕ) : sumRep (digitFamily 5 {0, 1, 3}) n % 4 ≠ 3 :=
  sumRep_baseFive_mod_four_ne_three n

/-- `R(n) ≠ 3` for every `n`. -/
theorem checkTwoReps_ne_three (n : ℕ) : sumRep (digitFamily 5 {0, 1, 3}) n ≠ 3 := by
  intro h
  have := sumRep_baseFive_mod_four_ne_three n
  rw [h] at this
  exact this rfl

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_eq_two_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_eq_two_iff

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_eq_two_iff'' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_eq_two_iff'

/-- info: 'checkTwoReps_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkTwoReps_7

/-- info: 'checkTwoReps_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkTwoReps_17

/-- info: 'checkTwoReps_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkTwoReps_6

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_mod_four_ne_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_mod_four_ne_three

/-- info: 'checkTwoReps_ne_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkTwoReps_ne_three
