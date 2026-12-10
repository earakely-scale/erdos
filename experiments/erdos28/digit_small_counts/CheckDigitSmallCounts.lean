import ErdosSwarm

/-!
# Checks for small positive representation counts in digit blocks

The radix-four example uses digits `{2, 3}`. All sums of two length-two
numbers in this alphabet carry into a third digit.
-/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

example (q : ℕ) (D : Finset ℕ) (k B : ℕ) :
    digitSmallTargets q D k B = (range (2 * q ^ k)).filter fun n =>
      0 < sumRep (digitBlock q D k : Set ℕ) n ∧ sumRep (digitBlock q D k : Set ℕ) n ≤ B := by
  ext n
  simp [mem_digitSmallTargets]

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (k B : ℕ) :
    (digitSmallTargets q D (k + 1) B).card ≤
      D.card * (digitSmallTargets q D k B).card +
        2 * q * (digitSmallTargets q D k (B / 2)).card :=
  card_digitSmallTargets_succ_le (by omega) hD k B

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    {p : ℕ} (hp : 4 * q ≤ 2 ^ p) (k B : ℕ) :
    2 ^ k * (digitSmallTargets q D k B).card ≤ B ^ p * (2 * D.card + 1) ^ k :=
  two_pow_mul_card_digitSmallTargets_le (by omega) hD hp k B

example : digitSmallTargets 3 ∅ 0 1 = {0} := by decide

example : digitSmallTargets 3 ∅ 2 9 = ∅ := by decide

example (q : ℕ) (D : Finset ℕ) (k : ℕ) : digitSmallTargets q D k 0 = ∅ :=
  digitSmallTargets_cap_zero q D k

-- The block is {10,11,14,15}. At cap two, 23 is absent and 25 has four representations.
example : digitSmallTargets 4 {2, 3} 2 2 = {20, 21, 22, 24, 26, 28, 29, 30} := by decide +kernel

example : cnt (digitBlock 4 {2, 3} 2) 23 = 0 ∧ cnt (digitBlock 4 {2, 3} 2) 25 = 4 := by decide

/-- info: 'ErdosSwarm.Erdos28Windows.card_digitSmallTargets_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_digitSmallTargets_succ_le

/-- info: 'ErdosSwarm.Erdos28Windows.two_pow_mul_card_digitSmallTargets_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_pow_mul_card_digitSmallTargets_le
