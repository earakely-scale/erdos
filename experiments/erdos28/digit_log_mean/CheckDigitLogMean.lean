import ErdosSwarm

/-! Finite and density checks for the lower bound from ordinary digit counts. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

example {q : ℕ} {D : Finset ℕ} {α s : ℝ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hα : 0 ≤ α) (hs : 0 < s) (k : ℕ) :
    (({n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α} ∩ Set.Iio (q ^ k)).ncard : ℝ) ≤
      ((q : ℝ) ^ (s * α) * ∑ r ∈ range q, (sumRep (D : Set ℕ) r : ℝ) ^ (-s)) ^ k :=
  ncard_sumRep_digitFamily_le_rpow_of_digit_counts hq hD hcover hα hs k

example {q : ℕ} {D : Finset ℕ} {α : ℝ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) (hα : 0 ≤ α)
    (hgap : α * q * Real.log q < ∑ r ∈ range q, Real.log (sumRep (D : Set ℕ) r)) :
    {n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 :=
  hasDensity_zero_sumRep_digitFamily_le_rpow_of_log_mean hq hD hcover hα hgap

private theorem digit_counts :
    sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 0 = 1 ∧
    sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 1 = 2 ∧
    sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 2 = 1 := by
  simp only [← cnt_eq_sumRep]
  decide

-- Ternary addition uses the three ordinary counts 1, 2, 1.
example {α : ℝ} (hα : 0 ≤ α) (h : α < Real.log 2 / (3 * Real.log 3)) :
    {n : ℕ | (sumRep (digitFamily 3 {0, 1}) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 := by
  apply hasDensity_zero_sumRep_digitFamily_le_rpow_of_log_mean (by decide) (by decide) (by decide) hα
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h' := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hlog)).mp h
  simp only [sum_range_succ, digit_counts.1, digit_counts.2.1, digit_counts.2.2]
  simpa [mul_assoc] using h'

-- At α=0 and s=1 the finite ternary bound is (1 + 1/2 + 1)^k.
example (k : ℕ) :
    (({n : ℕ | sumRep (digitFamily 3 {0, 1}) n ≤ 1} ∩ Set.Iio (3 ^ k)).ncard : ℝ) ≤
      (5 / 2 : ℝ) ^ k := by
  have h := ncard_sumRep_digitFamily_le_rpow_of_digit_counts (q := 3) (D := {0, 1})
    (α := 0) (s := 1) (by decide) (by decide) (by decide) le_rfl zero_lt_one k
  simp only [sum_range_succ, digit_counts.1, digit_counts.2.1, digit_counts.2.2] at h
  norm_num [-sumRep_def] at h
  exact h

-- Binary addition with D={0,1} allows the carry 1+1=2.
example {α : ℝ} (hα : 0 ≤ α) (h : α < 1 / 2) :
    {n : ℕ | (sumRep (digitFamily 2 {0, 1}) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 := by
  apply hasDensity_zero_sumRep_digitFamily_le_rpow_of_log_mean (by decide) (by decide) (by decide) hα
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' : α * 2 * Real.log 2 < Real.log 2 := by nlinarith [mul_pos (sub_pos.mpr h) hl]
  simp only [sum_range_succ, digit_counts.1, digit_counts.2.1]
  simpa using h'

/-- info: 'ErdosSwarm.Erdos28Windows.ncard_sumRep_digitFamily_le_rpow_of_digit_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ncard_sumRep_digitFamily_le_rpow_of_digit_counts

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_zero_sumRep_digitFamily_le_rpow_of_log_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_zero_sumRep_digitFamily_le_rpow_of_log_mean
