import ErdosSwarm

/-! Block log means and the carry gain for binary and ternary digits in Erdős #28. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

example (q : ℕ) (D : Finset ℕ) (k : ℕ) :
    digitBlockLogMean q D k =
      (∑ n ∈ range (q ^ k), Real.log (sumRep (digitFamily q D) n)) / (q : ℝ) ^ k := rfl

section

variable {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q)
  (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)

example (j k : ℕ) :
    digitBlockLogMean q D j + digitBlockLogMean q D k ≤ digitBlockLogMean q D (j + k) :=
  digitBlockLogMean_superadditive hq hD hcover j k

example {b : ℕ} (hb : 1 ≤ b) {α : ℝ} (hα : 0 ≤ α)
    (h : α * b * Real.log q < digitBlockLogMean q D b) :
    {n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 :=
  hasDensity_zero_sumRep_digitFamily_le_rpow_of_block_log_mean hq hD hcover hb hα h

example (h : ∃ a ∈ D, ∃ b ∈ D, q ≤ a + b) :
    2 * digitBlockLogMean q D 1 < digitBlockLogMean q D 2 :=
  two_mul_digitBlockLogMean_one_lt_two_of_carry hq hD hcover h

end

-- The product of the finite representation counts can be evaluated with natural arithmetic.
private theorem mean_eq_log_product {q : ℕ} {D : Finset ℕ} (hq : 0 < q) (h0 : 0 ∈ D)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (k : ℕ) :
    digitBlockLogMean q D k =
      Real.log ((∏ n ∈ range (q ^ k), cnt (digitBlock q D k) n) : ℕ) / (q : ℝ) ^ k := by
  rw [digitBlockLogMean, Nat.cast_prod, Real.log_prod]
  · congr 1
    exact sum_congr rfl fun n hn => congrArg (fun x : ℕ => Real.log x)
      ((sumRep_digitFamily_eq_block_of_lt hq h0 (mem_range.mp hn)).trans (cnt_eq_sumRep _ _).symm)
  · intro n hn
    rw [cnt_eq_sumRep]
    exact (Nat.cast_pos.mpr (one_le_sumRep_digitBlock hq hcover (mem_range.mp hn))).ne'

-- The four binary counts are 1, 2, 3, 4.
private theorem binary_two : digitBlockLogMean 2 {0, 1} 2 = Real.log 24 / 4 := by
  rw [mean_eq_log_product (by decide) (by decide) (by decide),
    show (∏ n ∈ range (2 ^ 2), cnt (digitBlock 2 {0, 1} 2) n) = 24 by decide]
  norm_num

example {α : ℝ} (hα : 0 ≤ α) (h : α < Real.log 24 / (8 * Real.log 2)) :
    {n : ℕ | (sumRep (digitFamily 2 {0, 1}) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 := by
  apply hasDensity_zero_sumRep_digitFamily_le_rpow_of_block_log_mean (b := 2)
    (by decide) (by decide) (by decide) (by decide) hα
  rw [binary_two]
  have h' := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)))).mp h
  push_cast
  linarith

-- With ternary digits 0 and 1, the logarithmic mean doubles exactly.
example : digitBlockLogMean 3 {0, 1} 2 = 2 * digitBlockLogMean 3 {0, 1} 1 := by
  rw [mean_eq_log_product (by decide) (by decide) (by decide),
    mean_eq_log_product (by decide) (by decide) (by decide),
    show (∏ n ∈ range (3 ^ 2), cnt (digitBlock 3 {0, 1} 2) n) = 64 by decide,
    show (∏ n ∈ range (3 ^ 1), cnt (digitBlock 3 {0, 1} 1) n) = 2 by decide]
  push_cast
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
  norm_num
  ring

/-- info: 'ErdosSwarm.Erdos28Windows.digitBlockLogMean_superadditive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitBlockLogMean_superadditive

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_zero_sumRep_digitFamily_le_rpow_of_block_log_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_zero_sumRep_digitFamily_le_rpow_of_block_log_mean

/-- info: 'ErdosSwarm.Erdos28Windows.two_mul_digitBlockLogMean_one_lt_two_of_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_mul_digitBlockLogMean_one_lt_two_of_carry
