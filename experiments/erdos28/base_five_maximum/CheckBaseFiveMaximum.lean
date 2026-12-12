import ErdosSwarm

/-!
# Checks for the largest base-five representation counts
-/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

local notation "R" => sumRep (digitFamily 5 {0, 1, 3})

example (j : ℕ) : IsGreatest (R '' Set.Iio (5 ^ (2 * j))) (6 ^ j) :=
  isGreatest_sumRep_baseFive_even j

example (j : ℕ) : IsGreatest (R '' Set.Iio (5 ^ (2 * j + 3))) (14 * 6 ^ j) :=
  isGreatest_sumRep_baseFive_odd j

example : IsGreatest (R '' Set.Iio 1) 1 := isGreatest_sumRep_baseFive_even 0
example : IsGreatest (R '' Set.Iio 5) 2 := isGreatest_sumRep_baseFive_one
example : IsGreatest (R '' Set.Iio 25) 6 := isGreatest_sumRep_baseFive_even 1
example : IsGreatest (R '' Set.Iio 125) 14 := isGreatest_sumRep_baseFive_odd 0
example : IsGreatest (R '' Set.Iio 625) 36 := isGreatest_sumRep_baseFive_even 2
example : IsGreatest (R '' Set.Iio 3125) 84 := isGreatest_sumRep_baseFive_odd 1

-- Count the ordered pairs in the digit blocks directly at the two seed words.
private theorem count_at {k n : ℕ} (hn : n < 5 ^ k) :
    R n = cnt (digitBlock 5 {0, 1, 3} k) n :=
  (sumRep_digitFamily_eq_block_of_lt (by decide) (by decide) hn).trans (cnt_eq_sumRep _ _).symm

example : R 21 = 6 := by
  rw [count_at (k := 2) (by decide)]
  decide

example : R 106 = 14 := by
  rw [count_at (k := 3) (by decide)]
  decide

-- At the sharp cap all three-digit targets appear in the small-count statistic.
example : baseFiveSmallCount 3 14 = 125 := by
  have bounded (n : ℕ) (hn : n ∈ range (5 ^ 3)) : R n ≤ 14 :=
    (isGreatest_sumRep_baseFive_odd 0).2 ⟨n, mem_range.mp hn, rfl⟩
  unfold baseFiveSmallCount
  rw [filter_true_of_mem bounded, card_range]
  decide

/-- info: 'ErdosSwarm.Erdos28Windows.isGreatest_sumRep_baseFive_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_sumRep_baseFive_even

/-- info: 'ErdosSwarm.Erdos28Windows.isGreatest_sumRep_baseFive_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_sumRep_baseFive_one

/-- info: 'ErdosSwarm.Erdos28Windows.isGreatest_sumRep_baseFive_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_sumRep_baseFive_odd
