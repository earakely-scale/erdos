import ErdosSwarm

/-!
# Checks for the odd-width base-five maximizers (Erdős #28)

`R n` counts ordered pairs of base-five numbers with digits `0, 1, 3` that sum to `n`.
Below `5^(2j+3)` its maximum `14 * 6^j` is attained exactly at the `j + 1` integers of the words
`(14)^i 114 (14)^(j-i)`, read from the least significant digit.
-/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

local notation "R" => sumRep (digitFamily 5 {0, 1, 3})

example (j n : ℕ) (hn : n < 5 ^ (2 * j + 3)) :
    R n = 14 * 6 ^ j ↔
      ∃ i ≤ j, n = 7 * (25 ^ i - 1) / 8 + 106 * 25 ^ i +
        125 * 25 ^ i * (7 * (25 ^ (j - i) - 1) / 8) :=
  sumRep_baseFive_eq_odd_max_iff j n hn

example (j : ℕ) :
    ((range (5 ^ (2 * j + 3))).filter (fun n => R n = 14 * 6 ^ j)).card = j + 1 :=
  card_filter_sumRep_baseFive_eq_odd_max j

example (j n : ℕ) (hn : n < 5 ^ (2 * j + 3)) :
    R n = 14 * 6 ^ j ↔ ∃ i ≤ j, 8 * n + 20 * 25 ^ i + 7 = 35 * 25 ^ (j + 1) :=
  sumRep_baseFive_eq_odd_max_iff_closed j n hn

-- Width 3: the word 114, that is 106, is the only target with 14 representations.
example : (range (5 ^ 3)).filter (fun n => R n = 14) = {106} := by
  ext n
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨hn, h⟩
    obtain ⟨i, hi, rfl⟩ := (sumRep_baseFive_eq_odd_max_iff 0 n hn).1 (h.trans (by norm_num))
    obtain rfl : i = 0 := by omega
    norm_num
  · rintro rfl
    refine ⟨by norm_num, ?_⟩
    rw [show (14 : ℕ) = 14 * 6 ^ 0 by norm_num]
    exact (sumRep_baseFive_eq_odd_max_iff 0 106 (by norm_num)).2 ⟨0, le_rfl, by norm_num⟩

-- Width 5: the words 11414 and 14114, that is 2731 and 2671, are the only targets with 84.
example : (range (5 ^ 5)).filter (fun n => R n = 84) = {2671, 2731} := by
  ext n
  simp only [mem_filter, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hn, h⟩
    obtain ⟨i, hi, rfl⟩ := (sumRep_baseFive_eq_odd_max_iff 1 n hn).1 (h.trans (by norm_num))
    interval_cases i <;> norm_num
  · have h84 : (84 : ℕ) = 14 * 6 ^ 1 := by norm_num
    rintro (rfl | rfl) <;> refine ⟨by norm_num, ?_⟩ <;> rw [h84]
    · exact (sumRep_baseFive_eq_odd_max_iff 1 2671 (by norm_num)).2 ⟨1, le_rfl, by norm_num⟩
    · exact (sumRep_baseFive_eq_odd_max_iff 1 2731 (by norm_num)).2 ⟨0, by norm_num, by norm_num⟩

-- The counts at widths 3, 5 and 7.
example : ((range (5 ^ 3)).filter (fun n => R n = 14)).card = 1 :=
  card_filter_sumRep_baseFive_eq_odd_max 0
example : ((range (5 ^ 5)).filter (fun n => R n = 84)).card = 2 :=
  card_filter_sumRep_baseFive_eq_odd_max 1
example : ((range (5 ^ 7)).filter (fun n => R n = 504)).card = 3 :=
  card_filter_sumRep_baseFive_eq_odd_max 2

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_eq_odd_max_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_eq_odd_max_iff

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_eq_odd_max_iff_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_eq_odd_max_iff_closed

/-- info: 'ErdosSwarm.Erdos28Windows.card_filter_sumRep_baseFive_eq_odd_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_filter_sumRep_baseFive_eq_odd_max
