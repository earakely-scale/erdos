import ErdosSwarm

/-! Check the exact no-carry digit product and moment formula, the value at zero, a missing
digit in radix 5 with `D = {0, 1}`, and the ternary moments `(2 + 2^p)^k` for `D = {0, 1}`. -/

open AdditiveCombinatorics Finset ErdosSwarm.Erdos28Windows

example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (n : ℕ) :
    sumRep (digitFamily q D) n = ((Nat.digits q n).map (sumRep (D : Set ℕ))).prod :=
  sumRep_digitFamily_eq_prod_digits hq hD h0 hnc n

example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) (p k : ℕ) (_hp : 1 ≤ p) :
    ∑ n ∈ range (q ^ k), sumRep (digitFamily q D) n ^ p =
      (∑ r ∈ range q, sumRep (D : Set ℕ) r ^ p) ^ k :=
  sum_range_sumRep_digitFamily_pow_of_noCarry hq hD h0 hnc p k

-- R(0) = 1: zero has no digits, so the product is empty.
example {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hnc : ∀ a ∈ D, ∀ b ∈ D, a + b < q) : sumRep (digitFamily q D) 0 = 1 := by
  rw [sumRep_digitFamily_eq_prod_digits hq hD h0 hnc, Nat.digits_zero, List.map_nil,
    List.prod_nil]

-- Radix 5 with `D = {0, 1}`: the digit `3` has no ordinary representation.

private theorem sub5 : ({0, 1} : Finset ℕ) ⊆ range 5 := by decide
private theorem nc5 : ∀ a ∈ ({0, 1} : Finset ℕ), ∀ b ∈ ({0, 1} : Finset ℕ), a + b < 5 := by
  decide

example : sumRep (({0, 1} : Finset ℕ) : Set ℕ) 3 = 0 := by
  rw [← cnt_eq_sumRep]; decide

-- 8 has radix-5 digits [3, 1], so its count is d(3) · d(1) = 0 · 2.
example : sumRep (digitFamily 5 {0, 1}) 8 = 0 := by
  have hd : Nat.digits 5 8 = [3, 1] := by norm_num
  rw [sumRep_digitFamily_eq_prod_digits (by decide) sub5 (by decide) nc5, hd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ← cnt_eq_sumRep]
  decide

-- 6 has radix-5 digits [1, 1], so its count is d(1)^2 = 4.
example : sumRep (digitFamily 5 {0, 1}) 6 = 4 := by
  have hd : Nat.digits 5 6 = [1, 1] := by norm_num
  rw [sumRep_digitFamily_eq_prod_digits (by decide) sub5 (by decide) nc5, hd]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ← cnt_eq_sumRep]
  decide

-- Brute force over the two-digit block agrees with both values.
example : sumRep (digitFamily 5 {0, 1}) 8 = 0 ∧ sumRep (digitFamily 5 {0, 1}) 6 = 4 := by
  rw [sumRep_digitFamily_eq_block_of_lt (k := 2) (by decide) (by decide) (by decide),
    sumRep_digitFamily_eq_block_of_lt (k := 2) (by decide) (by decide) (by decide),
    ← cnt_eq_sumRep, ← cnt_eq_sumRep]
  decide

-- Ternary with `D = {0, 1}`: the digit counts are `1, 2, 1`.

private theorem sub3 : ({0, 1} : Finset ℕ) ⊆ range 3 := by decide
private theorem nc3 : ∀ a ∈ ({0, 1} : Finset ℕ), ∀ b ∈ ({0, 1} : Finset ℕ), a + b < 3 := by
  decide

private theorem ternary_moments (p k : ℕ) :
    ∑ n ∈ range (3 ^ k), sumRep (digitFamily 3 {0, 1}) n ^ p = (2 + 2 ^ p) ^ k := by
  rw [sum_range_sumRep_digitFamily_pow_of_noCarry (by decide) sub3 (by decide) nc3]
  have h0 : sumRep (({0, 1} : Finset ℕ) : Set ℕ) 0 = 1 := by rw [← cnt_eq_sumRep]; decide
  have h1 : sumRep (({0, 1} : Finset ℕ) : Set ℕ) 1 = 2 := by rw [← cnt_eq_sumRep]; decide
  have h2 : sumRep (({0, 1} : Finset ℕ) : Set ℕ) 2 = 1 := by rw [← cnt_eq_sumRep]; decide
  rw [sum_range_succ, sum_range_succ, sum_range_one, h0, h1, h2, one_pow]
  ring

example (p k : ℕ) (_hp : 1 ≤ p) :
    ∑ n ∈ range (3 ^ k), sumRep (digitFamily 3 {0, 1}) n ^ p = (2 + 2 ^ p) ^ k :=
  ternary_moments p k

-- Brute force over the two-digit ternary block: the second moment is (2 + 2^2)^2 = 36.
example : ∑ n ∈ range (3 ^ 2), sumRep (digitBlock 3 {0, 1} 2 : Set ℕ) n ^ 2 = 36 := by
  simp only [← cnt_eq_sumRep]
  decide

example : ∑ n ∈ range (3 ^ 2), sumRep (digitFamily 3 {0, 1}) n ^ 2 = 36 := by
  rw [ternary_moments]
  norm_num

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_digitFamily_eq_prod_digits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumRep_digitFamily_eq_prod_digits

/--
info: 'ErdosSwarm.Erdos28Windows.sum_range_sumRep_digitFamily_pow_of_noCarry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_range_sumRep_digitFamily_pow_of_noCarry
