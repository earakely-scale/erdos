import ErdosSwarm

/-! Check that no target has exactly three representations by the base-five digits `{0, 1, 3}`,
so the cap-three count equals the cap-two count `(k + 2) 2^k - 1`. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

example (n : ℕ) : sumRep (digitFamily 5 {0, 1, 3}) n ≠ 3 :=
  sumRep_baseFive_ne_three n

example (k : ℕ) :
    ((range (5 ^ k)).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n ≤ 3) =
      (range (5 ^ k)).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n ≤ 2 := by
  apply filter_congr
  intro n _
  have := sumRep_baseFive_ne_three n
  omega

example (k : ℕ) :
    ((range (5 ^ k)).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n ≤ 3).card + 1 =
      (k + 2) * 2 ^ k :=
  baseFiveSmallCount_three_add_one k

example (k : ℕ) : baseFiveSmallCount k 3 = baseFiveSmallCount k 2 :=
  baseFiveSmallCount_three k

-- The column count `a` is never `3`, and the invariant starts at the column `(1, 0)`.
example {k n : ℕ} (hn : n < 5 ^ k) : (baseFivePair k n).1 ≠ 3 :=
  baseFivePair_fst_ne_three hn

example : CapThreeInv (1, 0) := by simp [CapThreeInv]

-- Direct enumeration of ordered pairs in the two-digit block: no target has exactly three.
example : ((range 25).filter fun n => cnt (digitBlock 5 {0, 1, 3} 2) n = 3).card = 0 := by
  decide

-- The first three cap-three counts.
example : [0, 1, 2].map (fun k => baseFiveSmallCount k 3) = [1, 5, 15] := by
  simp only [List.map_cons, List.map_nil, baseFiveSmallCount_three]
  simp only [baseFiveSmallCount_eq_iterate]
  decide

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_ne_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumRep_baseFive_ne_three

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveSmallCount_three_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms baseFiveSmallCount_three_add_one
