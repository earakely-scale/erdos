import ErdosSwarm

/-! Lean-checked bounds `log 12 / (5 log 5) ≤ digitLogExponent 5 {0, 1, 3} ≤ log 18 / (5 log 5)` for the
base-five digits `{0, 1, 3}` (Erdős #28), from `ErdosSwarm/Erdos28BaseFiveBounds.lean`. The upper bound
is strictly below the alphabet-size bound `digitLogExponent_lt_card` (`(2 log 3 - log 5) / log 5`), because
`18 · 5⁵ = 56250 < 59049 = 3¹⁰`. The fixture also restates the steps of the lower bound and evaluates the
run length on small examples. -/

open ErdosSwarm.Erdos28Windows AdditiveCombinatorics Finset

-- The two bounds.
example : Real.log 12 / (5 * Real.log 5) ≤ digitLogExponent 5 {0, 1, 3} :=
  le_digitLogExponent_baseFive

example : digitLogExponent 5 {0, 1, 3} ≤ Real.log 18 / (5 * Real.log 5) :=
  digitLogExponent_baseFive_le

-- The upper bound beats the alphabet-size bound for `D = {0, 1, 3}`, `|D| = 3`.
example : Real.log 18 / (5 * Real.log 5) <
    (2 * Real.log ({0, 1, 3} : Finset ℕ).card - Real.log 5) / Real.log 5 := by
  have hlog : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hcard : ({0, 1, 3} : Finset ℕ).card = 3 := by decide
  rw [hcard, div_lt_div_iff₀ (by positivity) hlog]
  have h : Real.log (18 * 5 ^ 5) < Real.log (3 ^ 10) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  push_cast at h ⊢
  nlinarith

-- Steps of the lower bound, for every `k` and `n < 5 ^ k`.
example {k n : ℕ} (hn : n < 5 ^ k) :
    12 * baseFiveTotal k n ^ 5 ≤ ∏ t ∈ range 5, baseFiveTotal (k + 1) (n + 5 ^ k * t) :=
  twelve_mul_pow_le_prod_baseFiveTotal hn

example (k : ℕ) :
    (5 : ℝ) ^ k * k * Real.log 12 ≤ 5 * ∑ n ∈ range (5 ^ k), Real.log (baseFiveTotal k n) :=
  pow_mul_log_twelve_le_sum_log_baseFiveTotal k

example {k n : ℕ} (hn : n < 5 ^ k) :
    baseFiveTotal k n ≤ 3 ^ baseFiveRun k n * sumRep (digitBlock 5 {0, 1, 3} k : Set ℕ) n :=
  baseFiveTotal_le_pow_mul hn

example (k : ℕ) : 2 * ∑ n ∈ range (5 ^ k), baseFiveRun k n ≤ 3 * 5 ^ k :=
  two_mul_sum_baseFiveRun_le k

example (k : ℕ) :
    (k : ℝ) * Real.log 12 / 5 - 3 / 2 * Real.log 3 ≤ digitBlockLogMean 5 {0, 1, 3} k :=
  digitBlockLogMean_baseFive_ge k

-- The total is the pair sum `A + B`.
example (k n : ℕ) : baseFiveTotal k n =
    sumRep (digitBlock 5 {0, 1, 3} k : Set ℕ) n +
      sumRep (digitBlock 5 {0, 1, 3} k : Set ℕ) (5 ^ k + n) := rfl

example (k n : ℕ) : baseFiveRun k n ≤ k := baseFiveRun_le k n

example : baseFiveRun 1 5 = 0 ∧ baseFiveRun 2 5 = 2 := by decide

-- Run lengths: `59 = (2 1 4)₅` has top run `2`, `19 = (0 3 4)₅` has run `1`, `24 = (0 4 4)₅` has run `1`,
-- `12 = (0 2 2)₅` has run `3`, and the run sums for `k ≤ 3` (`0, 3, 24, 147`) meet `2 ∑ ≤ 3 · 5 ^ k`.
example : baseFiveRun 3 59 = 2 ∧ baseFiveRun 3 19 = 1 ∧ baseFiveRun 3 24 = 1 ∧ baseFiveRun 3 12 = 3 := by
  decide

example : (List.range 4).map (fun k => ∑ n ∈ range (5 ^ k), baseFiveRun k n) = [0, 3, 24, 147] := by
  decide +kernel

/--
info: 'ErdosSwarm.Erdos28Windows.le_digitLogExponent_baseFive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms le_digitLogExponent_baseFive

/--
info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_baseFive_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms digitLogExponent_baseFive_le

/--
info: 'ErdosSwarm.Erdos28Windows.digitBlockLogMean_baseFive_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms digitBlockLogMean_baseFive_ge
