import ErdosSwarm

/-! Check divisibility in the base-five digit family, including the empty word. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

example (k m : ℕ) :
    ((range (5 ^ k)).filter fun n => ¬ 2 ^ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      ∑ j ∈ range m, k.choose j * 4 ^ (k - j) :=
  card_baseFive_not_dvd_le_sum_choose k m

example (m : ℕ) : {n : ℕ | 2 ^ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n}.HasDensity 1 :=
  hasDensity_one_two_pow_dvd_sumRep_baseFive m

example (k : ℕ) :
    ((range (5 ^ k)).filter fun n => ¬ 2 ^ 0 ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card = 0 :=
  Nat.eq_zero_of_le_zero (by simpa only [range_zero, sum_empty] using
    card_baseFive_not_dvd_le_sum_choose k 0)

example : {n : ℕ | 1 ∣ sumRep (digitFamily 5 {0, 1, 3}) n}.HasDensity 1 :=
  hasDensity_one_two_pow_dvd_sumRep_baseFive 0

example (m : ℕ) :
    ((range (5 ^ 0)).filter fun n => ¬ 2 ^ (m + 1) ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card = 1 := by
  have hzero : sumRep (digitFamily 5 {0, 1, 3}) 0 = 1 := by
    rw [sumRep_digitFamily_eq_block_of_lt (k := 0) (by decide) (by decide) (by decide),
      ← cnt_eq_sumRep]
    decide
  have hpow : 1 < 2 ^ (m + 1) := one_lt_pow₀ (by decide) (by omega)
  have hn : ¬ 2 ^ (m + 1) ∣ 1 := fun h => hpow.not_ge (Nat.le_of_dvd (by decide) h)
  simp only [pow_zero, range_one, filter_singleton, hzero, if_pos hn, card_singleton]

example : 4 ∣ sumRep (digitFamily 5 {0, 1, 3}) 24 := by
  simpa only [show (Nat.digits 5 24).count 4 = 2 by decide, show (2 : ℕ) ^ 2 = 4 by decide] using
    two_pow_count_four_dvd_sumRep_baseFive 24

-- Compute the exceptional count for divisibility by four directly from the finite block.
example :
    ((range 25).filter fun n => ¬ 4 ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card = 18 := by
  have h : (range 25).filter (fun n => ¬ 4 ∣ sumRep (digitFamily 5 {0, 1, 3}) n) =
      (range 25).filter (fun n => ¬ 4 ∣ cnt (digitBlock 5 {0, 1, 3} 2) n) := by
    apply filter_congr
    intro n hn
    rw [sumRep_digitFamily_eq_block_of_lt (k := 2) (by decide) (by decide) (mem_range.mp hn),
      ← cnt_eq_sumRep]
  rw [h]
  decide

/-- info: 'ErdosSwarm.Erdos28Windows.two_pow_count_four_dvd_sumRep_baseFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_pow_count_four_dvd_sumRep_baseFive

/-- info: 'ErdosSwarm.Erdos28Windows.card_baseFive_not_dvd_le_sum_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_baseFive_not_dvd_le_sum_choose

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_one_two_pow_dvd_sumRep_baseFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_one_two_pow_dvd_sumRep_baseFive
