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

example {j n : ℕ} (hn : n < 5 ^ (2 * j)) :
    R n = 6 ^ j ↔ 8 * n + 7 = 7 * 25 ^ j := sumRep_baseFive_even_eq_max_iff hn

example (j : ℕ) :
    ((range (5 ^ (2 * j))).filter fun n => R n = 6 ^ j) = {7 * (25 ^ j - 1) / 8} :=
  filter_sumRep_baseFive_even_max j

example {n : ℕ} (hn : n < 5) : R n = 2 ↔ n = 1 ∨ n = 3 ∨ n = 4 :=
  sumRep_baseFive_one_eq_max_iff hn

example : ((range 1).filter fun n => R n = 1) = {0} := filter_sumRep_baseFive_even_max 0
example : R 0 = 1 :=
  (sumRep_baseFive_even_eq_max_iff (j := 0) (n := 0) (by decide)).2 (by decide)
example : R 546 = 36 :=
  (sumRep_baseFive_even_eq_max_iff (j := 2) (n := 546) (by decide)).2 (by decide)
example : R 545 ≠ 36 := by
  intro h
  have := (sumRep_baseFive_even_eq_max_iff (j := 2) (n := 545) (by decide)).1 h
  omega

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

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_even_eq_max_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_even_eq_max_iff

/-- info: 'ErdosSwarm.Erdos28Windows.filter_sumRep_baseFive_even_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms filter_sumRep_baseFive_even_max

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_one_eq_max_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_one_eq_max_iff
