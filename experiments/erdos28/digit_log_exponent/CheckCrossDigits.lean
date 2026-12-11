import ErdosSwarm

/-! Square-radix examples and the density statement for arbitrarily small positive exponents. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Filter Finset
open scoped Pointwise Topology

example : crossDigits 2 = {0, 1, 2} ∧ crossDigits 3 = {0, 1, 2, 3, 6} := by decide

example : (crossDigits 2).card = 3 ∧ (crossDigits 3).card = 5 :=
  ⟨card_crossDigits (by decide : 0 < 2), card_crossDigits (by decide : 0 < 3)⟩

example : ∀ r < 9, ∃ a ∈ crossDigits 3, ∃ b ∈ crossDigits 3, a + b = r :=
  crossDigits_cover (by decide : 0 < 3)

example : sumRep (crossDigits 2 : Set ℕ) 0 = 1 ∧ sumRep (crossDigits 2 : Set ℕ) 3 = 2 := by
  rw [← cnt_eq_sumRep, ← cnt_eq_sumRep]
  decide

example : 2 ≤ sumRep (crossDigits 3 : Set ℕ) 8 :=
  two_le_sumRep_crossDigits (by decide) (by decide) (by decide)

-- This alphabet can also produce an outgoing carry.
example : 6 ∈ crossDigits 3 ∧ 9 ≤ 6 + 6 := by decide

example : 0 < digitLogExponent 4 (crossDigits 2) ∧ digitLogExponent 4 (crossDigits 2) < 1 := by
  have hm : 0 < 2 := by decide
  refine ⟨digitLogExponent_pos (by decide) (crossDigits_subset hm) (crossDigits_cover hm), ?_⟩
  simpa only [Nat.cast_ofNat, Nat.reducePow, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] using
    crossDigits_exponent_lt (by decide : 1 < 2)

example : (8 / 9 : ℝ) * Real.log 2 ≤ digitLogExponent 9 (crossDigits 3) * Real.log 9 ∧
    digitLogExponent 9 (crossDigits 3) < Real.log 2 / Real.log 3 := by
  have hl := log_two_mul_le_crossDigits_exponent (by decide : 1 < 3)
  have hu := crossDigits_exponent_lt (by decide : 1 < 3)
  norm_num only [Nat.cast_ofNat, Nat.reducePow] at hl hu
  exact ⟨hl, hu⟩

example : Tendsto (fun m : ℕ => digitLogExponent (m ^ 2) (crossDigits m)) atTop (𝓝 0) :=
  tendsto_crossDigits_exponent

example {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (D : Finset ℕ), 1 < q ∧ D ⊆ range q ∧
      (∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) ∧
      0 < digitLogExponent q D ∧ digitLogExponent q D < ε ∧
      digitFamily q D + digitFamily q D = Set.univ ∧
      {n : ℕ | (n : ℝ) ^ ε ≤ (sumRep (digitFamily q D) n : ℝ)}.HasDensity 0 := by
  obtain ⟨m, hm, hpos, hlt, hsum, hdens⟩ := exists_crossDigits_exponent_lt hε
  have hm0 : 0 < m := by omega
  exact ⟨m ^ 2, crossDigits m, one_lt_pow₀ hm (by decide), crossDigits_subset hm0,
    crossDigits_cover hm0, hpos, hlt, hsum, hdens⟩

/-- info: 'ErdosSwarm.Erdos28Windows.card_crossDigits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_crossDigits

/-- info: 'ErdosSwarm.Erdos28Windows.log_two_mul_le_crossDigits_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_two_mul_le_crossDigits_exponent

/-- info: 'ErdosSwarm.Erdos28Windows.crossDigits_exponent_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossDigits_exponent_lt

/-- info: 'ErdosSwarm.Erdos28Windows.tendsto_crossDigits_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_crossDigits_exponent

/-- info: 'ErdosSwarm.Erdos28Windows.exists_crossDigits_exponent_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_crossDigits_exponent_lt
