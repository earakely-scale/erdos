import ErdosSwarm

/-! Check the uniform interval counts for `m^t ∣ R(n)` in the base-five digit family `{0, 1, 3}`,
including a nonzero offset, `t = 0`, `j = 0` and a direct enumeration of one window. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows ErdosSwarm.Erdos28BaseFiveIntervals Finset

-- The binomial bound in every window `[H, H + Q^j)`, `Q = 5^(m+2)`.
example (m H j t : ℕ) (hm : 2 ≤ m) :
    ((Ico H (H + (5 ^ (m + 2)) ^ j)).filter
        fun n => ¬ m ^ t ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      ∑ i ∈ range (min t (j + 1)), j.choose i * (5 ^ (m + 2) - 1) ^ (j - i) :=
  card_Ico_not_pow_dvd_sumRep_baseFive_le hm H j t

-- The exponential bound on the proportion.
example (m H j t : ℕ) (hm : 2 ≤ m) :
    (((Ico H (H + (5 ^ (m + 2)) ^ j)).filter
        fun n => ¬ m ^ t ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card : ℝ) /
        ((5 : ℝ) ^ (m + 2)) ^ j ≤
      2 ^ t * (1 - 1 / (2 * (5 : ℝ) ^ (m + 2))) ^ j :=
  card_Ico_not_pow_dvd_sumRep_baseFive_div_le hm H j t

-- The special block of the first step's word, above any `k` low digits.
example (m k n : ℕ) (hm : 2 ≤ m) (hn : n < 5 ^ k) :
    baseFivePair (k + (m + 2)) (n + 5 ^ k * Nat.ofDigits 5 (baseFiveModulusWord m)) =
      (4 * m * (2 * (baseFivePair k n).1 + (baseFivePair k n).2), 0) :=
  baseFivePair_wordValue hm hn

example : baseFiveModulusWord 2 = [3, 1, 0, 4] ∧ wordValue 2 = 508 ∧ wordValue 3 = 2558 := by
  decide

-- `t = 0`: the bound is the empty sum.
example (m H j : ℕ) (hm : 2 ≤ m) :
    ((Ico H (H + (5 ^ (m + 2)) ^ j)).filter
        fun n => ¬ m ^ 0 ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤ 0 :=
  (card_Ico_not_pow_dvd_sumRep_baseFive_le hm H j 0).trans_eq (by simp)

-- `j = 0`: a window of length one has at most one failure, for every `t ≥ 1`.
example (m H t : ℕ) (hm : 2 ≤ m) :
    ((Ico H (H + 1)).filter
        fun n => ¬ m ^ (t + 1) ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤ 1 := by
  simpa using card_Ico_not_pow_dvd_sumRep_baseFive_le hm H 0 (t + 1)

-- A nonzero offset with the composite modulus `6`: `Q = 5^8`, one block, `t = 1`.
example :
    ((Ico 7 (7 + 5 ^ 8)).filter
        fun n => ¬ 6 ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤ 5 ^ 8 - 1 := by
  simpa using card_Ico_not_pow_dvd_sumRep_baseFive_le (m := 6) (by norm_num) 7 1 1

-- A nonzero offset with `m = 3`, two blocks and `t = 2`: at most `Q^2 - 1` failures.
example :
    ((Ico 100 (100 + (5 ^ 5) ^ 2)).filter
        fun n => ¬ 3 ^ 2 ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      (5 ^ 5 - 1) ^ 2 + 2 * (5 ^ 5 - 1) := by
  have h := card_Ico_not_pow_dvd_sumRep_baseFive_le (m := 3) (by norm_num) 100 2 2
  simpa [sum_range_succ] using h

-- Direct enumeration of one window: for `m = 2`, `H = 7`, `t = 1`, exactly 51 of the 625
-- targets have `R(n)` odd, below the bound `624`.
example :
    ((Ico 7 (7 + 5 ^ 4)).filter
        fun n => ¬ 2 ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card = 51 := by
  simp only [sumRep_baseFive_eq_foldl]
  decide +kernel

example : (((Ico 7 (7 + (5 ^ (2 + 2)) ^ 1)).filter
    fun n => ¬ 2 ^ 1 ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card) ≤ 624 := by
  simpa using card_Ico_not_pow_dvd_sumRep_baseFive_le (m := 2) le_rfl 7 1 1

-- The special block for `m = 2` gives `R(508) = 16`, counted directly in the length-4 block.
example : sumRep (digitFamily 5 {0, 1, 3}) 508 = 16 := by
  rw [sumRep_digitFamily_eq_block_of_lt (k := 4) (by decide) (by decide) (by decide),
    ← cnt_eq_sumRep]
  decide +kernel

/-- info: 'ErdosSwarm.Erdos28BaseFiveIntervals.card_Ico_not_pow_dvd_sumRep_baseFive_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_Ico_not_pow_dvd_sumRep_baseFive_le

/-- info: 'ErdosSwarm.Erdos28BaseFiveIntervals.card_Ico_not_pow_dvd_sumRep_baseFive_div_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_Ico_not_pow_dvd_sumRep_baseFive_div_le

/-- info: 'ErdosSwarm.Erdos28BaseFiveIntervals.pow_blockHits_dvd_sumRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pow_blockHits_dvd_sumRep
