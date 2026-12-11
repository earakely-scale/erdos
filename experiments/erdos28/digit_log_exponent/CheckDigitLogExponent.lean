import ErdosSwarm

/-! Checks for the limiting block log exponent of a radix digit basis in Erdős #28. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Filter Finset
open scoped Topology

section

variable {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
  (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)

example : digitLogExponent q D =
    sSup ((fun k : ℕ => digitBlockLogMean q D k / ((k : ℝ) * Real.log q)) '' Set.Ici 1) := rfl

example : 0 ≤ digitLogExponent q D ∧ digitLogExponent q D ≤ 1 := digitLogExponent_mem_Icc D hq

example (k : ℕ) : digitBlockLogMean q D k ≤ digitLogExponent q D * k * Real.log q :=
  digitBlockLogMean_le_digitLogExponent_mul D hq k

example : Tendsto (fun k : ℕ => digitBlockLogMean q D k / ((k : ℝ) * Real.log q))
    atTop (𝓝 (digitLogExponent q D)) := tendsto_digitBlockLogMean_div hq hD hcover

example {α : ℝ} (hα : 0 ≤ α) (hlt : α < digitLogExponent q D) :
    {n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 :=
  hasDensity_zero_sumRep_digitFamily_le_rpow_of_lt_digitLogExponent hq hD hcover hα hlt

example (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) :
    digitLogExponent q D =
      (∑ r ∈ range q, Real.log (sumRep (D : Set ℕ) r)) / ((q : ℝ) * Real.log q) :=
  digitLogExponent_eq_of_noCarry hq hD hcover hnc

end

-- In base three the three digit sums have multiplicities one, two and one.
example : digitLogExponent 3 {0, 1} = Real.log 2 / (3 * Real.log 3) := by
  rw [digitLogExponent_eq_of_noCarry (by decide) (by decide) (by decide) (by decide)]
  have counts :
      sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 0 = 1 ∧
      sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 1 = 2 ∧
      sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 2 = 1 := by
    simp only [← cnt_eq_sumRep]
    decide
  simp only [sum_range_succ, counts.1, counts.2.1, counts.2.2]
  norm_num [-sumRep_def]

-- In base two the same digits produce a carry and the one-digit exponent is strictly smaller.
example : digitBlockLogMean 2 {0, 1} 1 / Real.log 2 < digitLogExponent 2 {0, 1} := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have gain := two_mul_digitBlockLogMean_one_lt_two_of_carry (q := 2) (D := {0, 1})
    (by decide) (by decide) (by decide) ⟨1, by decide, 1, by decide, by decide⟩
  calc
    _ < digitBlockLogMean 2 {0, 1} 2 / (2 * Real.log 2) := by
      apply (div_lt_div_iff₀ hlog (mul_pos (by norm_num) hlog)).mpr
      nlinarith [mul_lt_mul_of_pos_right gain hlog]
    _ ≤ _ := normalized_digitBlockLogMean_le {0, 1} (by decide) (k := 2) (by decide)

/-- info: 'ErdosSwarm.Erdos28Windows.tendsto_digitBlockLogMean_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_digitBlockLogMean_div

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_zero_sumRep_digitFamily_le_rpow_of_lt_digitLogExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_zero_sumRep_digitFamily_le_rpow_of_lt_digitLogExponent

/-- info: 'ErdosSwarm.Erdos28Windows.digitLogExponent_eq_of_noCarry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitLogExponent_eq_of_noCarry
