import ErdosSwarm

/-! Check the reset identity for ordinary counts, including a low block with incoming carry. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows
open ErdosSwarm.Erdos28BaseFiveIntervals (sumRep_baseFive_eq_foldl)

example {k n r : ℕ} (hn : n < 5 ^ k) (hr : r ∈ ({3, 4} : Finset ℕ)) (m : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (n + 5 ^ k * r + 5 ^ (k + 1) * m) =
      sumRep (digitFamily 5 {0, 1, 3}) (n + 5 ^ k * r) *
        sumRep (digitFamily 5 {0, 1, 3}) m :=
  sumRep_baseFive_mul_of_reset hn hr m

example {r : ℕ} (hr : r ∈ ({3, 4} : Finset ℕ)) (m : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (r + 5 * m) =
      sumRep (digitFamily 5 {0, 1, 3}) r * sumRep (digitFamily 5 {0, 1, 3}) m := by
  simpa using sumRep_baseFive_mul_of_reset (k := 0) (n := 0) (by decide) hr m

-- The low digit 1 gives the pair (2, 1). A reset at 3 gives (5, 0), and one at 4 gives (6, 0).
example : sumRep (digitFamily 5 {0, 1, 3}) 41 = 10 := by
  calc
    _ = sumRep (digitFamily 5 {0, 1, 3}) 16 * sumRep (digitFamily 5 {0, 1, 3}) 1 :=
      sumRep_baseFive_mul_of_reset (k := 1) (n := 1) (r := 3) (by decide) (by decide) 1
    _ = 10 := by rw [sumRep_baseFive_eq_foldl 16, sumRep_baseFive_eq_foldl 1]; decide

example : sumRep (digitFamily 5 {0, 1, 3}) 46 = 12 := by
  calc
    _ = sumRep (digitFamily 5 {0, 1, 3}) 21 * sumRep (digitFamily 5 {0, 1, 3}) 1 :=
      sumRep_baseFive_mul_of_reset (k := 1) (n := 1) (r := 4) (by decide) (by decide) 1
    _ = 12 := by rw [sumRep_baseFive_eq_foldl 21, sumRep_baseFive_eq_foldl 1]; decide

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_mul_of_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_mul_of_reset
