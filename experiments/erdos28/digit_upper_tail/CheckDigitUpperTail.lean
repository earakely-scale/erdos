import ErdosSwarm

/-! Real moments and both sides of the typical exponent for no-carry digit families. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (s : ℝ) (k : ℕ) :
    ∑ n ∈ range (q ^ k), (sumRep (digitFamily q D) n : ℝ) ^ s =
      (∑ r ∈ range q, (sumRep (D : Set ℕ) r : ℝ) ^ s) ^ k :=
  sum_range_sumRep_digitFamily_rpow_of_noCarry hq hD h0 hnc s k

example {q : ℕ} {D : Finset ℕ} {α : ℝ} (hq : 2 ≤ q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q)
    (hcover : ∀ r < q, 1 ≤ sumRep (D : Set ℕ) r)
    (hgap : ∑ r ∈ range q, Real.log (sumRep (D : Set ℕ) r) < α * q * Real.log q) :
    {n : ℕ | (n : ℝ) ^ α ≤ (sumRep (digitFamily q D) n : ℝ)}.HasDensity 0 :=
  hasDensity_zero_rpow_le_sumRep_digitFamily_of_noCarry hq hD h0 hnc hcover hgap

private theorem counts :
    sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 0 = 1 ∧
    sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 1 = 2 ∧
    sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 2 = 1 ∧
    sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 3 = 0 ∧
    sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 4 = 0 := by
  simp only [← cnt_eq_sumRep]
  decide

-- Digits 3 and 4 have no representations in radix 5.
example (s : ℝ) (hs : 0 < s) (k : ℕ) :
    ∑ n ∈ range (5 ^ k), (sumRep (digitFamily 5 {0, 1}) n : ℝ) ^ s =
      (2 + (2 : ℝ) ^ s) ^ k := by
  rw [sum_range_sumRep_digitFamily_rpow_of_noCarry (by decide) (by decide) (by decide) (by decide)]
  simp only [sum_range_succ, sum_range_zero, counts.1, counts.2.1, counts.2.2.1,
    counts.2.2.2.1, counts.2.2.2.2, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Real.one_rpow,
    Real.zero_rpow hs.ne', zero_add, add_zero]
  ring

private theorem ternary_log_sum :
    ∑ r ∈ range 3, Real.log (sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) r) = Real.log 2 := by
  simp only [sum_range_succ, sum_range_zero, counts.1, counts.2.1, counts.2.2.1]
  norm_num

-- The second moment bounds the number of square-root exceedances in each ternary shell.
example (k : ℕ) :
    (({n : ℕ | (n : ℝ) ^ (1 / 2 : ℝ) ≤ (sumRep (digitFamily 3 {0, 1}) n : ℝ)} ∩
      Set.Ico (3 ^ k) (3 ^ (k + 1))).ncard : ℝ) ≤ 6 * 2 ^ k := by
  have h := ncard_rpow_le_sumRep_digitFamily_shell_of_noCarry (q := 3) (D := {0, 1})
    (α := 1 / 2) (s := 2) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) k
  simp only [sum_range_succ, sum_range_zero, counts.1, counts.2.1, counts.2.2.1] at h
  norm_num [-sumRep_def, Real.rpow_neg_one] at h
  exact h

-- Above the threshold the upper tail has density zero.
example {α : ℝ} (h : Real.log 2 / (3 * Real.log 3) < α) :
    {n : ℕ | (n : ℝ) ^ α ≤ (sumRep (digitFamily 3 {0, 1}) n : ℝ)}.HasDensity 0 := by
  have hden : 0 < 3 * Real.log 3 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  apply hasDensity_zero_rpow_le_sumRep_digitFamily_of_noCarry (by decide) (by decide)
    (by decide) (by decide)
  · exact fun _ hr => one_le_sumRep_digit (by decide) hr
  · rw [ternary_log_sum]
    simpa [mul_assoc] using (div_lt_iff₀ hden).mp h

-- The accepted log-mean theorem (t-caf2e4a59d) gives the lower tail.
example {α : ℝ} (hα : 0 ≤ α) (h : α < Real.log 2 / (3 * Real.log 3)) :
    {n : ℕ | (sumRep (digitFamily 3 {0, 1}) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 := by
  have hden : 0 < 3 * Real.log 3 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  apply hasDensity_zero_sumRep_digitFamily_le_rpow_of_log_mean (by decide) (by decide)
    (by decide) hα
  rw [ternary_log_sum]
  simpa [mul_assoc] using (lt_div_iff₀ hden).mp h

/-- info: 'ErdosSwarm.Erdos28Windows.sum_range_sumRep_digitFamily_rpow_of_noCarry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_range_sumRep_digitFamily_rpow_of_noCarry

/-- info: 'ErdosSwarm.Erdos28Windows.ncard_rpow_le_sumRep_digitFamily_shell_of_noCarry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ncard_rpow_le_sumRep_digitFamily_shell_of_noCarry

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_zero_rpow_le_sumRep_digitFamily_of_noCarry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_zero_rpow_le_sumRep_digitFamily_of_noCarry
