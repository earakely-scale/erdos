import ErdosSwarm

/-! The typical exponents of covering digit alphabets are dense in `[0, 1]` (Erdős #28). -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Filter Finset
open scoped Pointwise Topology

-- The smallest power-of-two thickenings: radix 4 with `{0, 1, 2}`, radix 8 with `{0, …, 5}`.
example : powThickenRadix 0 1 = 4 ∧ powThickenDigits 0 1 = {0, 1, 2} := by decide

example : powThickenRadix 1 1 = 8 ∧ powThickenDigits 1 1 = {0, 1, 2, 3, 4, 5} := by decide

example (A B : ℕ) : powThickenRadix A B = 2 ^ (A + 2 * B) := by
  rw [powThickenRadix, ← pow_mul, ← pow_add, mul_comm B]

example : 1 < powThickenRadix 0 1 ∧
    ∀ r < powThickenRadix 1 1, ∃ a ∈ powThickenDigits 1 1, ∃ b ∈ powThickenDigits 1 1,
      a + b = r :=
  ⟨(powThicken_covering 0 (by decide)).1, (powThicken_covering 1 (by decide)).2.2⟩

-- The finite squeeze `(1 - 4^{-B}) A ≤ τ (A + 2B) < A + 2`.
example (A : ℕ) {B : ℕ} (hB : 0 < B) :
    (1 - 1 / (4 : ℝ) ^ B) * A ≤
        digitLogExponent (powThickenRadix A B) (powThickenDigits A B) * (A + 2 * B) ∧
      digitLogExponent (powThickenRadix A B) (powThickenDigits A B) * (A + 2 * B) < A + 2 :=
  powThicken_exponent_bounds A hB

-- Endpoint 0: `L = 1`, `m = 2 ^ n`, so the exponent is below `2 / (2n)`.
example : Tendsto (fun n : ℕ => digitLogExponent (powThickenRadix (0 * n) (1 * n))
    (powThickenDigits (0 * n) (1 * n))) atTop (𝓝 0) := by
  simpa using tendsto_powThicken_exponent 0 (b := 1) (by decide)

-- θ = 1/2: `L = 4 ^ n = m ^ 2`.
example : Tendsto (fun n : ℕ => digitLogExponent (powThickenRadix (2 * n) (1 * n))
    (powThickenDigits (2 * n) (1 * n))) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_powThicken_exponent 2 (b := 1) (by decide)
  norm_num at h ⊢
  exact h

-- Unequal powers: `L = 2 ^ n`, `m ^ 2 = 4 ^ n`, limit `1/3`.
example : Tendsto (fun n : ℕ => digitLogExponent (powThickenRadix (1 * n) (1 * n))
    (powThickenDigits (1 * n) (1 * n))) atTop (𝓝 (1 / 3)) := by
  have h := tendsto_powThicken_exponent 1 (b := 1) (by decide)
  norm_num at h ⊢
  exact h

-- `L = 8 ^ n`, `m ^ 2 = 4 ^ n`, limit `3/5`.
example : Tendsto (fun n : ℕ => digitLogExponent (powThickenRadix (3 * n) (1 * n))
    (powThickenDigits (3 * n) (1 * n))) atTop (𝓝 (3 / 5)) := by
  have h := tendsto_powThicken_exponent 3 (b := 1) (by decide)
  norm_num at h ⊢
  exact h

-- The closure equality and its four sample points.
example : closure coveringDigitExponents = Set.Icc 0 1 := closure_coveringDigitExponents

example : (0 : ℝ) ∈ closure coveringDigitExponents ∧ (1 : ℝ) ∈ closure coveringDigitExponents ∧
    (1 / 2 : ℝ) ∈ closure coveringDigitExponents ∧
    (1 / 3 : ℝ) ∈ closure coveringDigitExponents := by
  rw [closure_coveringDigitExponents]
  norm_num

-- Every attained exponent lies in `(0, 1]`.
example : coveringDigitExponents ⊆ Set.Ioc 0 1 := by
  rintro _ ⟨q, D, hq, hD, hc, rfl⟩
  exact ⟨digitLogExponent_pos hq hD hc, (digitLogExponent_mem_Icc D hq).2⟩

-- The all-θ approximation at the endpoints and at 1/2.
example {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ, ∃ D : Finset ℕ, 1 < q ∧ D ⊆ range q ∧
    (∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) ∧ |digitLogExponent q D - 0| < ε :=
  exists_digitLogExponent_near (by norm_num) hε

example {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ, ∃ D : Finset ℕ, 1 < q ∧ D ⊆ range q ∧
    (∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) ∧ |digitLogExponent q D - 1| < ε :=
  exists_digitLogExponent_near (by norm_num) hε

example {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ, ∃ D : Finset ℕ, 1 < q ∧ D ⊆ range q ∧
    (∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) ∧ |digitLogExponent q D - 1 / 2| < ε :=
  exists_digitLogExponent_near (by norm_num) hε

-- The density-one sandwich, with the sumset all of `ℕ`, at θ = 1/3, 0 and 1.
example {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ, ∃ D : Finset ℕ, 1 < q ∧ D ⊆ range q ∧
    (∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) ∧ |digitLogExponent q D - 1 / 3| < ε ∧
    digitFamily q D + digitFamily q D = Set.univ ∧
    {n : ℕ | (n : ℝ) ^ (1 / 3 - ε) < sumRep (digitFamily q D) n ∧
      (sumRep (digitFamily q D) n : ℝ) < (n : ℝ) ^ (1 / 3 + ε)}.HasDensity 1 :=
  exists_digitFamily_sumRep_sandwich (by norm_num) hε

example {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ, ∃ D : Finset ℕ, 1 < q ∧ D ⊆ range q ∧
    (∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) ∧ |digitLogExponent q D - 0| < ε ∧
    digitFamily q D + digitFamily q D = Set.univ ∧
    {n : ℕ | (n : ℝ) ^ (0 - ε) < sumRep (digitFamily q D) n ∧
      (sumRep (digitFamily q D) n : ℝ) < (n : ℝ) ^ (0 + ε)}.HasDensity 1 :=
  exists_digitFamily_sumRep_sandwich (by norm_num) hε

example {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ, ∃ D : Finset ℕ, 1 < q ∧ D ⊆ range q ∧
    (∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) ∧ |digitLogExponent q D - 1| < ε ∧
    digitFamily q D + digitFamily q D = Set.univ ∧
    {n : ℕ | (n : ℝ) ^ (1 - ε) < sumRep (digitFamily q D) n ∧
      (sumRep (digitFamily q D) n : ℝ) < (n : ℝ) ^ (1 + ε)}.HasDensity 1 :=
  exists_digitFamily_sumRep_sandwich (by norm_num) hε

/-- info: 'ErdosSwarm.Erdos28Windows.powThicken_covering' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms powThicken_covering

/-- info: 'ErdosSwarm.Erdos28Windows.powThicken_exponent_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms powThicken_exponent_bounds

/-- info: 'ErdosSwarm.Erdos28Windows.tendsto_powThicken_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_powThicken_exponent

/-- info: 'ErdosSwarm.Erdos28Windows.exists_digitLogExponent_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_digitLogExponent_near

/-- info: 'ErdosSwarm.Erdos28Windows.closure_coveringDigitExponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closure_coveringDigitExponents

/-- info: 'ErdosSwarm.Erdos28Windows.exists_digitFamily_sumRep_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_digitFamily_sumRep_sandwich
