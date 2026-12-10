import ErdosSwarm

/-! Positive moments and the upper tail for digit families with carries. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

-- The moment bound from the two incoming carry states, for every real `s > 0`.
example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ∑ n ∈ range (q ^ k), (sumRep (digitFamily q D) n : ℝ) ^ s ≤
      (∑ r ∈ range q, ((max (digitResiduePairs q D r).card
        (digitResiduePairs q D ((r + q - 1) % q)).card : ℕ) : ℝ) ^ s) ^ k :=
  sum_range_sumRep_digitFamily_rpow_le_of_carry hq hD h0 hs.le k

-- The upper tail for an alphabet covering every ordinary digit, with carries allowed.
example {q : ℕ} {D : Finset ℕ} {β : ℝ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)
    (hgap : ∑ r ∈ range q, Real.log ((max (digitResiduePairs q D r).card
      (digitResiduePairs q D ((r + q - 1) % q)).card : ℕ) : ℝ) < β * q * Real.log q) :
    {n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily q D) n : ℝ)}.HasDensity 0 :=
  hasDensity_zero_rpow_le_sumRep_digitFamily_of_carry hq hD hcover hgap

-- Binary digits `{0, 1}`: both cyclic counts are `2`, so `c(0) = c(1) = 2`.
example : (digitResiduePairs 2 {0, 1} 0).card = 2 ∧ (digitResiduePairs 2 {0, 1} 1).card = 2 := by
  decide

private theorem binary_counts : carryDigitCount 2 {0, 1} 0 = 2 ∧ carryDigitCount 2 {0, 1} 1 = 2 := by
  decide

-- Radix four with digits `{0, 1, 2}` carries, since `2 + 2 = 4`. The cyclic counts are
-- `(2, 2, 3, 2)` and the carry-state counts are `c = (2, 2, 3, 3)`.
example : (digitResiduePairs 4 {0, 1, 2} 0).card = 2 ∧ (digitResiduePairs 4 {0, 1, 2} 1).card = 2 ∧
    (digitResiduePairs 4 {0, 1, 2} 2).card = 3 ∧ (digitResiduePairs 4 {0, 1, 2} 3).card = 2 := by
  decide

private theorem four_counts : carryDigitCount 4 {0, 1, 2} 0 = 2 ∧ carryDigitCount 4 {0, 1, 2} 1 = 2 ∧
    carryDigitCount 4 {0, 1, 2} 2 = 3 ∧ carryDigitCount 4 {0, 1, 2} 3 = 3 := by
  decide

example : ∃ a ∈ ({0, 1, 2} : Finset ℕ), ∃ b ∈ ({0, 1, 2} : Finset ℕ), 4 ≤ a + b := by decide

-- The first moment for binary digits: `∑_{n < 2^k} R(n) ≤ 4^k`.
example (k : ℕ) :
    ∑ n ∈ range (2 ^ k), (sumRep (digitFamily 2 {0, 1}) n : ℝ) ≤ 4 ^ k := by
  have h := sum_range_sumRep_digitFamily_rpow_le_of_carry (q := 2) (D := {0, 1}) (s := 1)
    (by decide) (by decide) (by decide) zero_le_one k
  simp only [sum_range_succ, sum_range_zero, binary_counts.1, binary_counts.2, Real.rpow_one] at h
  norm_num [-sumRep_def] at h
  exact h

-- The first moment in radix four: `∑_{n < 4^k} R(n) ≤ (2 + 2 + 3 + 3)^k = 10^k`.
example (k : ℕ) :
    ∑ n ∈ range (4 ^ k), (sumRep (digitFamily 4 {0, 1, 2}) n : ℝ) ≤ 10 ^ k := by
  have h := sum_range_sumRep_digitFamily_rpow_le_of_carry (q := 4) (D := {0, 1, 2}) (s := 1)
    (by decide) (by decide) (by decide) zero_le_one k
  simp only [sum_range_succ, sum_range_zero, four_counts.1, four_counts.2.1, four_counts.2.2.1,
    four_counts.2.2.2, Real.rpow_one] at h
  norm_num [-sumRep_def] at h
  exact h

-- Binary digits: above `β = 1` the upper tail has density zero.
example {β : ℝ} (hβ : 1 < β) :
    {n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily 2 {0, 1}) n : ℝ)}.HasDensity 0 := by
  apply hasDensity_zero_rpow_le_sumRep_digitFamily_of_carry (by decide) (by decide) (by decide)
  simp only [sum_range_succ, sum_range_zero, binary_counts.1, binary_counts.2]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast
  nlinarith

-- Radix four `{0, 1, 2}`: `log 36 < (2/3)·4·log 4` because `3^6 < 2^10`, so the targets
-- with `n^(2/3) ≤ R(n)` have density zero.
example : {n : ℕ | (n : ℝ) ^ (2 / 3 : ℝ) ≤ (sumRep (digitFamily 4 {0, 1, 2}) n : ℝ)}.HasDensity 0 := by
  apply hasDensity_zero_rpow_le_sumRep_digitFamily_of_carry (by decide) (by decide) (by decide)
  simp only [sum_range_succ, sum_range_zero, four_counts.1, four_counts.2.1, four_counts.2.2.1,
    four_counts.2.2.2]
  have h := Real.log_lt_log (by norm_num) (by norm_num : ((3 : ℝ) ^ 6) < 2 ^ 10)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  push_cast
  rw [h4]
  linarith

/-- info: 'ErdosSwarm.Erdos28Windows.sum_range_sumRep_digitFamily_rpow_le_of_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_range_sumRep_digitFamily_rpow_le_of_carry

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_zero_rpow_le_sumRep_digitFamily_of_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_zero_rpow_le_sumRep_digitFamily_of_carry
