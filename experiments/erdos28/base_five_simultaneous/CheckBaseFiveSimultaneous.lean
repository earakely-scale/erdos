import ErdosSwarm

/-! Check the uniform interval and proportion bounds for simultaneous divisibility.
The last finite example counts diagonal pairs independently of the forcing words. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

example {h : ℕ} (hh : 2 ≤ h) (H J : ℕ) :
    let Q := 5 ^ (2 * Nat.log 2 (h - 1) + 4)
    ((Ico H (H + Q ^ J)).filter fun n =>
      ¬ (Icc 1 h).lcm id ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤ (h - 1) * (Q - 1) ^ J :=
  card_Ico_not_dvd_lcm_sumRep_baseFive_le hh H J

example {h : ℕ} (hh : 2 ≤ h) (H : ℕ) :
    let Q := 5 ^ (2 * Nat.log 2 (h - 1) + 4)
    (((Ico H (H + Q ^ (h * Q))).filter fun n =>
      ¬ (Icc 1 h).lcm id ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card : ℝ) /
      (Q : ℝ) ^ (h * Q) ≤ ((h : ℝ) - 1) / 2 ^ h :=
  proportion_Ico_not_dvd_lcm_sumRep_baseFive_le hh H

-- At h = 3, the two moduli share a six-digit block width and their lcm is six.
example (J : ℕ) :
    ((Ico 37 (37 + 15625 ^ J)).filter fun n => ¬ 6 ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      2 * 15624 ^ J :=
  card_Ico_not_dvd_lcm_sumRep_baseFive_le (h := 3) (by decide) 37 J

example {h : ℕ} (hh : 2 ≤ h) (H : ℕ) :
    ((Ico H (H + 1)).filter fun n =>
      ¬ (Icc 1 h).lcm id ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤ h - 1 := by
  simpa only [pow_zero, mul_one] using card_Ico_not_dvd_lcm_sumRep_baseFive_le hh H 0

-- The shifted interval crosses 625. An odd count has exactly one diagonal pair.
example :
    ((Ico 621 1246).filter fun n => ¬ 2 ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card = 27 := by
  have heq : (Ico 621 1246).filter (fun n => ¬ 2 ∣ sumRep (digitFamily 5 {0, 1, 3}) n) =
      (Ico 621 1246).filter (fun n => Even n ∧ n / 2 ∈ digitBlock 5 {0, 1, 3} 4) := by
    apply filter_congr
    intro n hn
    have hn' := (mem_Ico.mp hn).2
    have hhalf : n / 2 < 5 ^ 4 := by change n / 2 < 625; omega
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd, ErdosSwarm.Erdos28.sumRep_odd_iff,
      mem_digitFamily_iff_mem_digitBlock_of_lt (by decide) (by decide) hhalf]
  rw [heq]
  decide +kernel

/-- info: 'ErdosSwarm.Erdos28Windows.card_Ico_not_dvd_lcm_sumRep_baseFive_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_Ico_not_dvd_lcm_sumRep_baseFive_le

/-- info: 'ErdosSwarm.Erdos28Windows.proportion_Ico_not_dvd_lcm_sumRep_baseFive_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proportion_Ico_not_dvd_lcm_sumRep_baseFive_le
