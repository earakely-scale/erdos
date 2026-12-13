import ErdosSwarm

/-! Check the targets with a unique representation: `R(n) = 1` exactly when every base-five
digit of `n` is `0` or `2`. Instances: `60 = 220₅` and `62 = 222₅` give `R = 1`, while
`7 = 12₅` has the digit `1`, so `R(7) ≠ 1` (a brute-force count gives `R(7) = 2`:
`7 = 1 + 6 = 6 + 1`, with `6 = 11₅`). -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows

example (w : List ℕ) (p : ℕ × ℕ) :
    p.1 ≤ (w.foldl (fun p r => baseFiveStep r p) p).1 :=
  le_foldl_baseFiveStep_fst w p

example (n : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) n = 1 ↔ ∀ r ∈ Nat.digits 5 n, r = 0 ∨ r = 2 :=
  sumRep_baseFive_eq_one_iff n

/-- `R(60) = 1`: `60 = 220₅`. -/
theorem checkUniqueReps_60 : sumRep (digitFamily 5 {0, 1, 3}) 60 = 1 := by
  rw [sumRep_baseFive_eq_one_iff]; norm_num

/-- `R(62) = 1`: `62 = 222₅`. -/
theorem checkUniqueReps_62 : sumRep (digitFamily 5 {0, 1, 3}) 62 = 1 := by
  rw [sumRep_baseFive_eq_one_iff]; norm_num

/-- `R(7) ≠ 1`: `7 = 12₅` has the digit `1`. -/
theorem checkUniqueReps_7 : sumRep (digitFamily 5 {0, 1, 3}) 7 ≠ 1 := by
  rw [Ne, sumRep_baseFive_eq_one_iff]; norm_num

/-- info: 'ErdosSwarm.Erdos28Windows.le_foldl_baseFiveStep_fst' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms le_foldl_baseFiveStep_fst

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_eq_one_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_eq_one_iff

/-- info: 'checkUniqueReps_60' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkUniqueReps_60

/-- info: 'checkUniqueReps_62' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkUniqueReps_62

/-- info: 'checkUniqueReps_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkUniqueReps_7
