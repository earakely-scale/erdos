import ErdosSwarm

/-!
# Checks for the binomial bound on small representation counts in digit blocks

The ternary example uses digits `{0, 1}`. The length-two block is `{0, 1, 3, 4}`.
Its sums `0, …, 8` have ordered counts `1, 2, 1, 2, 4, 2, 1, 2, 1`, so
`E_2(1) = 4`, `E_2(2) = 8` and `E_2(4) = 9`.
-/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

-- The two statements, restated.

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) {k B l : ℕ}
    (hB : B < 2 ^ (l + 1)) :
    (digitSmallTargets q D k B).card ≤
      ∑ j ∈ range (l + 1), Nat.choose k j * (2 * q) ^ j * D.card ^ (k - j) :=
  card_digitSmallTargets_le_sum_choose hq hD hB

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (k : ℕ) :
    (digitSmallTargets q D k 1).card ≤ D.card ^ k :=
  card_digitSmallTargets_one_le hq hD k

-- Pascal's rule for the majorant, and the bound at `k = 0` (the sum is `1`).

example (x y k l : ℕ) :
    digitBinomialMajorant x y (k + 1) (l + 1) =
      y * digitBinomialMajorant x y k (l + 1) + x * digitBinomialMajorant x y k l :=
  digitBinomialMajorant_succ_succ x y k l

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) {B l : ℕ}
    (hB : B < 2 ^ (l + 1)) : (digitSmallTargets q D 0 B).card ≤ 1 := by
  have h := card_digitSmallTargets_le_sum_choose (k := 0) hq hD hB
  rwa [← digitBinomialMajorant, digitBinomialMajorant_zero_left] at h

example : digitSmallTargets 3 {0, 1} 0 5 = {0} := by decide

-- Cap `B = 0`: the bound reads `E_k(0) ≤ |D|^k`, and in fact `E_k(0) = 0`.

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (k : ℕ) :
    (digitSmallTargets q D k 0).card ≤ D.card ^ k :=
  (card_digitSmallTargets_le_sum_choose (k := k) (B := 0) (l := 0) hq hD (by norm_num)).trans_eq
    (by simp)

example (q : ℕ) (D : Finset ℕ) (k : ℕ) : (digitSmallTargets q D k 0).card = 0 := by simp

-- Empty alphabet: for `k > l` every term carries a positive power of `|D| = 0`.

example : ∑ j ∈ range (1 + 1), Nat.choose 2 j * (2 * 3) ^ j * (∅ : Finset ℕ).card ^ (2 - j) = 0 := by
  decide

example : (digitSmallTargets 3 ∅ 2 3).card = 0 := by
  have h := card_digitSmallTargets_le_sum_choose (k := 2) (B := 3) (l := 1) (by norm_num : 2 ≤ 3)
    (empty_subset _) (by norm_num)
  simpa [sum_range_succ] using h

example : digitSmallTargets 3 ∅ 2 3 = ∅ := by decide

-- The ternary alphabet `{0, 1}` at length two.

example : digitBlock 3 {0, 1} 2 = {0, 1, 3, 4} := by decide

example : (digitSmallTargets 3 {0, 1} 2 1).card = 4 := by decide +kernel
example : (digitSmallTargets 3 {0, 1} 2 2).card = 8 := by decide +kernel
example : (digitSmallTargets 3 {0, 1} 2 4).card = 9 := by decide +kernel

example : digitSmallTargets 3 {0, 1} 2 1 = {0, 2, 6, 8} := by decide +kernel

-- The bounds for these caps: `4 ≤ 2^2`, `8 ≤ 2^2 + 2·6·2 = 28`, `9 ≤ 28 + 6^2 = 64`.
example : (digitSmallTargets 3 {0, 1} 2 1).card ≤ ({0, 1} : Finset ℕ).card ^ 2 :=
  card_digitSmallTargets_one_le (by norm_num : 2 ≤ 3) (by decide) 2

example : ∑ j ∈ range (1 + 1), Nat.choose 2 j * (2 * 3) ^ j * ({0, 1} : Finset ℕ).card ^ (2 - j) = 28 := by
  decide

example : ∑ j ∈ range (2 + 1), Nat.choose 2 j * (2 * 3) ^ j * ({0, 1} : Finset ℕ).card ^ (2 - j) = 64 := by
  decide

example : (digitSmallTargets 3 {0, 1} 2 4).card ≤ 64 := by
  have h := card_digitSmallTargets_le_sum_choose (k := 2) (B := 4) (l := 2) (by norm_num : 2 ≤ 3)
    (show ({0, 1} : Finset ℕ) ⊆ range 3 by decide) (by norm_num)
  simpa [sum_range_succ] using h

/-- info: 'ErdosSwarm.Erdos28Windows.card_digitSmallTargets_le_sum_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_digitSmallTargets_le_sum_choose

/-- info: 'ErdosSwarm.Erdos28Windows.card_digitSmallTargets_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_digitSmallTargets_one_le
