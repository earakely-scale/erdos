import ErdosSwarm.Erdos28BaseFiveCarry
import ErdosSwarm.Erdos28DigitBinomialCounts

/-!
# Powers of two in base-five representation counts for Erdős #28

Let `R(n)` count ordered representations of `n` by two numbers with base-five
digits in `{0, 1, 3}`. Each digit 4 of the target contributes a common factor
of two to the two carry counts. Thus `2^m ∤ R(n)` requires fewer than `m` fours.
Counting these words gives a binomial upper bound below `5^k`. Their proportion
is at most `2^m (9/10)^k`, which gives natural density zero for the exceptional
targets at every fixed `m`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

private theorem dvd_baseFiveStep {d r : ℕ} {p : ℕ × ℕ} (hr : r < 5)
    (ha : d ∣ p.1) (hb : d ∣ p.2) :
    let e := if r = 4 then 2 * d else d
    e ∣ (baseFiveStep r p).1 ∧ e ∣ (baseFiveStep r p).2 := by
  have ha' := dvd_mul_of_dvd_right ha 2
  have hb' := dvd_mul_of_dvd_right hb 2
  interval_cases r
  · exact ⟨ha, hb'⟩
  · exact ⟨dvd_add ha' hb, ha⟩
  · exact ⟨dvd_add ha hb', hb⟩
  · exact ⟨dvd_add ha' hb, dvd_zero _⟩
  · change 2 * d ∣ 2 * p.1 + 2 * p.2 ∧ 2 * d ∣ 0
    rw [← Nat.mul_add]
    exact ⟨Nat.mul_dvd_mul_left 2 (dvd_add ha hb), dvd_zero _⟩

private theorem pow_count_four_dvd_pair (w : List ℕ) (hw : ∀ r ∈ w, r < 5) :
    let p := baseFivePair w.length (Nat.ofDigits 5 w)
    2 ^ w.count 4 ∣ p.1 ∧ 2 ^ w.count 4 ∣ p.2 := by
  induction w using List.reverseRecOn with
  | nil => simp [baseFivePair_zero]
  | append_singleton w r ih =>
    have hw' : ∀ s ∈ w, s < 5 := fun s hs => hw s (List.mem_append_left _ hs)
    have hr := hw r (by simp)
    obtain ⟨ha, hb⟩ := ih hw'
    have hn := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 5) hw'
    simp only [List.length_append, List.length_singleton, Nat.ofDigits_append,
      Nat.ofDigits_singleton, baseFivePair_succ hn hr, List.count_append]
    have hstep := dvd_baseFiveStep hr ha hb
    by_cases h : r = 4
    · simpa [h, pow_succ'] using hstep
    · simpa [h, List.count_cons_of_ne h] using hstep

/-- Each digit 4 of the target contributes a factor of two to its representation count. -/
theorem two_pow_count_four_dvd_sumRep_baseFive (n : ℕ) :
    2 ^ (Nat.digits 5 n).count 4 ∣ sumRep (digitFamily 5 {0, 1, 3}) n := by
  have h := (pow_count_four_dvd_pair (Nat.digits 5 n)
    (fun _ hr => Nat.digits_lt_base (by decide) hr)).1
  rw [sumRep_digitFamily_eq_block_of_lt (by decide) (by decide)
    (Nat.lt_base_pow_length_digits (by decide : 1 < 5))]
  simpa only [Nat.ofDigits_digits, baseFivePair] using h

private theorem count_four_add_mul {r : ℕ} (hr : r < 5) (t : ℕ) :
    (Nat.digits 5 (r + 5 * t)).count 4 =
      (Nat.digits 5 t).count 4 + if r = 4 then 1 else 0 := by
  by_cases h : r = 0 ∧ t = 0
  · obtain ⟨rfl, rfl⟩ := h
    decide
  · rw [Nat.digits_add 5 (by decide) r t hr (by tauto)]
    by_cases h4 : r = 4
    · simp [h4]
    · simp [h4, List.count_cons_of_ne h4]

/-- Number of length-`k` words with fewer than `m` fours, allowing leading zeros. -/
private def fewFours (k m : ℕ) : ℕ :=
  ∑ n ∈ range (5 ^ k), if (Nat.digits 5 n).count 4 < m then 1 else 0

private theorem fewFours_succ (k m : ℕ) :
    fewFours (k + 1) (m + 1) = 4 * fewFours k (m + 1) + fewFours k m := by
  unfold fewFours
  rw [pow_succ 5 k, sum_range_mul_radix, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  calc
    _ = ∑ r ∈ range 5,
        if (Nat.digits 5 t).count 4 + (if r = 4 then 1 else 0) < m + 1 then 1 else 0 :=
      sum_congr rfl fun r hr => by rw [count_four_add_mul (mem_range.mp hr)]
    _ = _ := by
      simp only [sum_range_succ, sum_range_zero, zero_add]
      norm_num
      split_ifs <;> omega

private theorem fewFours_eq_majorant (k l : ℕ) :
    fewFours k (l + 1) = digitBinomialMajorant 1 4 k l := by
  induction k generalizing l with
  | zero =>
    rw [digitBinomialMajorant_zero_left, fewFours, pow_zero, sum_range_one]
    simp
  | succ k ih =>
    rw [fewFours_succ]
    cases l with
    | zero => simp [ih, digitBinomialMajorant_succ_zero, show fewFours k 0 = 0 by simp [fewFours]]
    | succ l => rw [ih, ih, digitBinomialMajorant_succ_succ, one_mul]

private theorem card_not_dvd_le_fewFours (k m : ℕ) :
    ((range (5 ^ k)).filter fun n => ¬ 2 ^ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      fewFours k m := by
  simp only [fewFours, sum_boole, Nat.cast_id]
  apply card_le_card
  intro n hn
  obtain ⟨hn, hbad⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn, lt_of_not_ge fun h => hbad ?_⟩
  exact (pow_dvd_pow 2 h).trans (two_pow_count_four_dvd_sumRep_baseFive n)

/-- Binomial upper bound on failures of divisibility by `2^m` below a power of five. -/
theorem card_baseFive_not_dvd_le_sum_choose (k m : ℕ) :
    ((range (5 ^ k)).filter fun n => ¬ 2 ^ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      ∑ j ∈ range m, k.choose j * 4 ^ (k - j) := by
  apply (card_not_dvd_le_fewFours k m).trans_eq
  cases m with
  | zero => simp [fewFours]
  | succ l => simp [fewFours_eq_majorant, digitBinomialMajorant]

private theorem fewFours_le_geometric (k m : ℕ) :
    (fewFours k m : ℝ) ≤ 2 ^ m * (9 / 2 : ℝ) ^ k := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => simp [fewFours]
    | succ l =>
      rw [fewFours, pow_zero 5, sum_range_one]
      simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := l + 1))
  | succ k ih =>
    cases m with
    | zero => simp [fewFours]; positivity
    | succ l =>
      rw [fewFours_succ]
      push_cast
      calc
        _ ≤ 4 * (2 ^ (l + 1) * (9 / 2 : ℝ) ^ k) + 2 ^ l * (9 / 2 : ℝ) ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (l + 1)) (by norm_num)) (ih l)
        _ = _ := by rw [pow_succ 2, pow_succ (9 / 2 : ℝ)]; ring

/-- Every fixed power of two divides the base-five representation count on a set
of natural density one. -/
theorem hasDensity_one_two_pow_dvd_sumRep_baseFive (m : ℕ) :
    {n : ℕ | 2 ^ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n}.HasDensity 1 := by
  let S := {n : ℕ | 2 ^ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n}
  have hzero : Sᶜ.HasDensity 0 := by
    refine hasDensity_zero_of_radix_bound (q := 5) (by decide) (C := 2 ^ m) (ρ := 9 / 10)
      (by positivity) (by norm_num) (by norm_num) fun k => ?_
    have heq : Sᶜ ∩ Set.Iio (5 ^ k) =
        ↑((range (5 ^ k)).filter fun n => ¬ 2 ^ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n) := by
      ext n
      simp [S, and_comm]
    rw [heq, Set.ncard_coe_finset]
    calc
      _ ≤ (fewFours k m : ℝ) := Nat.cast_le.mpr (card_not_dvd_le_fewFours k m)
      _ ≤ 2 ^ m * (9 / 2 : ℝ) ^ k := fewFours_le_geometric k m
      _ = _ := by norm_num
  change S.HasDensity 1
  simpa using
    Erdos5.hasDensity_diff (Set.subset_univ _) hzero Set.HasDensity.univ_nat_hasDensity_one

end ErdosSwarm.Erdos28Windows
