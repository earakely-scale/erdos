import ErdosSwarm

/-! Exact log moments and deviations on represented digit blocks for Erdős #28. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset
open scoped Pointwise

section

variable {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
  (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q)

example (k : ℕ) :
    ∑ n ∈ digitBlock q (D + D) k, Real.log (sumRep (digitFamily q D) n) =
      ((D + D).card : ℝ) ^ k * k * digitSumLogMean D :=
  sum_log_sumRep_digitBlock_support hq hD h0 hnc k

example (k : ℕ) :
    ∑ n ∈ digitBlock q (D + D) k,
      (Real.log (sumRep (digitFamily q D) n) - k * digitSumLogMean D) ^ 2 =
        ((D + D).card : ℝ) ^ k * k * digitSumLogVariance D :=
  sum_sq_log_sumRep_digitBlock_support hq hD h0 hnc k

example {k : ℕ} {ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    (((digitBlock q (D + D) k).filter fun n =>
      (k : ℝ) * ε ≤ |Real.log (sumRep (digitFamily q D) n) - k * digitSumLogMean D|).card : ℝ) /
      (digitBlock q (D + D) k).card ≤ digitSumLogVariance D / (k * ε ^ 2) := by
  have hT : D + D ⊆ range q := by simpa only [add_subset_iff, mem_range] using hnc
  rw [card_digitBlock hT, Nat.cast_pow]
  exact card_log_sumRep_digitBlock_deviation_le hq hD h0 hnc hk hε

-- At length zero the sole represented target has count one and logarithm zero.
example :
    (∑ n ∈ digitBlock q (D + D) 0, Real.log (sumRep (digitFamily q D) n)) = 0 ∧
    (∑ n ∈ digitBlock q (D + D) 0, Real.log (sumRep (digitFamily q D) n) ^ 2) = 0 := by
  constructor
  · simpa only [Nat.cast_zero, mul_zero, zero_mul] using
      sum_log_sumRep_digitBlock_support hq hD h0 hnc 0
  · simpa only [Nat.cast_zero, mul_zero, zero_mul, sub_zero] using
      sum_sq_log_sumRep_digitBlock_support hq hD h0 hnc 0

end

private theorem singleton_moments :
    digitSumLogMean {0} = 0 ∧ digitSumLogVariance {0} = 0 := by
  have h : sumRep ({0} : Set ℕ) 0 = 1 := by
    simpa only [coe_singleton] using sumRep_zero_of_zero_mem (D := {0}) (by decide)
  simp [digitSumLogVariance, digitSumLogMean, h, -sumRep_def]

example (k : ℕ) :
    ∑ n ∈ digitBlock 5 ({0} + {0}) k, Real.log (sumRep (digitFamily 5 {0}) n) ^ 2 = 0 := by
  simpa only [singleton_moments.1, singleton_moments.2, mul_zero, sub_zero] using
    sum_sq_log_sumRep_digitBlock_support (q := 5) (D := {0}) (by decide)
      (by decide) (by decide) (by decide) k

private theorem support01 : ({0, 1} : Finset ℕ) + {0, 1} = {0, 1, 2} := by decide

private theorem counts01 :
    sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 0 = 1 ∧
    sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 1 = 2 ∧
    sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 2 = 1 := by
  simp only [← cnt_eq_sumRep]
  decide

private theorem mean01 : digitSumLogMean {0, 1} = Real.log 2 / 3 := by
  rw [digitSumLogMean, support01]
  simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton, counts01.1,
    counts01.2.1, counts01.2.2, Nat.cast_one, Nat.cast_ofNat, Real.log_one, zero_add, add_zero]
  norm_num

private theorem variance01 : digitSumLogVariance {0, 1} = 2 * (Real.log 2) ^ 2 / 9 := by
  rw [digitSumLogVariance, support01, mean01]
  simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton, counts01.1,
    counts01.2.1, counts01.2.2, Nat.cast_one, Nat.cast_ofNat, Real.log_one]
  norm_num
  ring

-- The sparse radix-five sumset has three choices per digit, with counts 1,2,1.
example (k : ℕ) :
    (∑ n ∈ digitBlock 5 {0, 1, 2} k, Real.log (sumRep (digitFamily 5 {0, 1}) n)) =
      (3 : ℝ) ^ k * k * (Real.log 2 / 3) ∧
    (∑ n ∈ digitBlock 5 {0, 1, 2} k,
      (Real.log (sumRep (digitFamily 5 {0, 1}) n) - k * (Real.log 2 / 3)) ^ 2) =
      (3 : ℝ) ^ k * k * (2 * (Real.log 2) ^ 2 / 9) := by
  have hcard : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
  constructor
  · simpa only [support01, hcard, Nat.cast_ofNat, mean01] using
      sum_log_sumRep_digitBlock_support (q := 5) (D := {0, 1}) (by decide)
        (by decide) (by decide) (by decide) k
  · simpa only [support01, hcard, Nat.cast_ofNat, mean01, variance01] using
      sum_sq_log_sumRep_digitBlock_support (q := 5) (D := {0, 1}) (by decide)
        (by decide) (by decide) (by decide) k

/-- info: 'ErdosSwarm.Erdos28Windows.sum_log_sumRep_digitBlock_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_log_sumRep_digitBlock_support

/-- info: 'ErdosSwarm.Erdos28Windows.sum_sq_log_sumRep_digitBlock_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_sq_log_sumRep_digitBlock_support

/-- info: 'ErdosSwarm.Erdos28Windows.card_log_sumRep_digitBlock_deviation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_log_sumRep_digitBlock_deviation_le
