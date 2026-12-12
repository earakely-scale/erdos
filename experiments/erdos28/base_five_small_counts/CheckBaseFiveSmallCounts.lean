import ErdosSwarm

/-! Check the binomial bounds and exact low-cap counts for the infinite base-five digit family. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

example {B l : ℕ} (hlo : 2 ^ l ≤ B) (hhi : B < 2 ^ (l + 1)) (k : ℕ) :
    (∑ j ∈ range (l + 1), k.choose j * 2 ^ j * 2 ^ (k - j)) ≤
        ((range (5 ^ k)).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n ≤ B).card ∧
      ((range (5 ^ k)).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n ≤ B).card ≤
        ∑ j ∈ range (l + 1), k.choose j * 3 ^ j * 2 ^ (k - j) :=
  baseFiveSmallCount_bounds hlo hhi k

example (k : ℕ) :
    ((range (5 ^ k)).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n ≤ 1).card = 2 ^ k :=
  baseFiveSmallCount_one k

example (k : ℕ) :
    ((range (5 ^ k)).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n ≤ 2).card + 1 =
      (k + 2) * 2 ^ k :=
  baseFiveSmallCount_two k

-- Every target below the radix power is represented, so cap one also counts equality.
example (k : ℕ) :
    ((range (5 ^ k)).filter fun n => sumRep (digitFamily 5 {0, 1, 3}) n = 1).card = 2 ^ k := by
  rw [← baseFiveSmallCount_one k, baseFiveSmallCount]
  congr 1
  apply filter_congr
  intro n hn
  rw [sumRep_digitFamily_eq_block_of_lt (by decide : 0 < 5) (by decide) (mem_range.mp hn)]
  have h := one_le_sumRep_digitBlock (D := {0, 1, 3}) (by decide : 0 < 5) (by decide) (mem_range.mp hn)
  omega

-- Counts at caps 0 through 4 for each of the first four block lengths.
example :
    [0, 1, 2, 3].map (fun k => [0, 1, 2, 3, 4].map (baseFiveSmallCount k)) =
      [[0, 1, 1, 1, 1], [0, 2, 5, 5, 5], [0, 4, 15, 15, 22], [0, 8, 39, 39, 76]] := by
  simp only [List.map_cons, List.map_nil, baseFiveSmallCount_eq_iterate]
  decide

-- Check the two-digit cap-four count by enumerating ordered pairs in the finite block.
example : ((range 25).filter fun n => cnt (digitBlock 5 {0, 1, 3} 2) n ≤ 4).card = 22 := by
  decide

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveSmallCount_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms baseFiveSmallCount_bounds

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveSmallCount_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms baseFiveSmallCount_one

/-- info: 'ErdosSwarm.Erdos28Windows.baseFiveSmallCount_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms baseFiveSmallCount_two
