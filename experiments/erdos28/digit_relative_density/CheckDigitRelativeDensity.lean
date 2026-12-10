import ErdosSwarm

/-! Both tails relative to a digit sumset, including the sparse radix-five example. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset
open scoped Pointwise

example {q : ℕ} {D : Finset ℕ} {α : ℝ} (hq : 2 ≤ q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (hm : 2 ≤ (D + D).card) (hα : 0 ≤ α)
    (hgap : α < ((∑ r ∈ D + D, Real.log (sumRep (D : Set ℕ) r)) / (D + D).card) / Real.log q) :
    {n : ℕ | (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0
      (digitFamily q D + digitFamily q D) :=
  hasDensity_zero_sumRep_digitFamily_le_rpow_on_sumset hq hD h0 hnc hm hα
    (by simpa only [div_div] using hgap)

example {q : ℕ} {D : Finset ℕ} {β : ℝ} (hq : 2 ≤ q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (hm : 2 ≤ (D + D).card)
    (hgap : ((∑ r ∈ D + D, Real.log (sumRep (D : Set ℕ) r)) / (D + D).card) / Real.log q < β) :
    {n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily q D) n : ℝ)}.HasDensity 0
      (digitFamily q D + digitFamily q D) :=
  hasDensity_zero_rpow_le_sumRep_digitFamily_on_sumset hq hD h0 hnc hm
    (by simpa only [div_div] using hgap)

private theorem radix_five_exponent :
    (∑ r ∈ ({0, 1} : Finset ℕ) + {0, 1}, Real.log (sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) r)) /
      ((({0, 1} : Finset ℕ) + {0, 1}).card * Real.log 5) = Real.log 2 / (3 * Real.log 5) := by
  have hT : ({0, 1} : Finset ℕ) + {0, 1} = range 3 := by decide
  have counts : sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 0 = 1 ∧
      sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 1 = 2 ∧
      sumRep (↑({0, 1} : Finset ℕ) : Set ℕ) 2 = 1 := by
    simp only [← cnt_eq_sumRep]
    decide
  rw [hT, card_range]
  simp only [sum_range_succ, sum_range_zero, counts.1, counts.2.1, counts.2.2]
  norm_num

example {α : ℝ} (hα : 0 ≤ α) (hgap : α < Real.log 2 / (3 * Real.log 5)) :
    {n : ℕ | (sumRep (digitFamily 5 {0, 1}) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0
      (digitFamily 5 {0, 1} + digitFamily 5 {0, 1}) :=
  hasDensity_zero_sumRep_digitFamily_le_rpow_on_sumset (by decide) (by decide) (by decide)
    (by decide) (by decide) hα (by simpa only [Nat.cast_ofNat, radix_five_exponent] using hgap)

example {β : ℝ} (hgap : Real.log 2 / (3 * Real.log 5) < β) :
    {n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily 5 {0, 1}) n : ℝ)}.HasDensity 0
      (digitFamily 5 {0, 1} + digitFamily 5 {0, 1}) :=
  hasDensity_zero_rpow_le_sumRep_digitFamily_on_sumset (by decide) (by decide) (by decide)
    (by decide) (by decide) (by simpa only [Nat.cast_ofNat, radix_five_exponent] using hgap)

example : (digitFamily 5 {0, 1} + digitFamily 5 {0, 1}).HasDensity 0 :=
  hasDensity_zero_digitFamily_add_self_of_missing_digit (r := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_zero_sumRep_digitFamily_le_rpow_on_sumset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_zero_sumRep_digitFamily_le_rpow_on_sumset

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_zero_rpow_le_sumRep_digitFamily_on_sumset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_zero_rpow_le_sumRep_digitFamily_on_sumset
