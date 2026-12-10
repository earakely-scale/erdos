import ErdosSwarm

/-!
# Checks for the exact prefix totals of digit blocks

`T(k)` sums the ordered representation counts of the `k`-digit block over the targets
below `q^k`. The checks restate the top-digit recurrence and the two closed forms, and
cover `k = 0` and the empty alphabet. They also recount `T₁₉(2)` and `T₇₁(1)` by
enumerating pairs, independently of the recurrence.
-/

open AdditiveCombinatorics Finset ErdosSwarm.Erdos28Windows

example (q : ℕ) (D : Finset ℕ) (k : ℕ) :
    digitPrefixTotal q D k = ∑ n ∈ range (q ^ k), sumRep (digitBlock q D k : Set ℕ) n := rfl

example (q : ℕ) (D : Finset ℕ) :
    digitLowPairs q D = ((D ×ˢ D).filter fun p => p.1 + p.2 < q - 1).card ∧
      digitEdgePairs q D = ((D ×ˢ D).filter fun p => p.1 + p.2 = q - 1).card :=
  ⟨rfl, rfl⟩

/-- The recurrence, for every radix and every alphabet `D ⊆ range q`. -/
example {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (k : ℕ) :
    digitPrefixTotal q D (k + 1) =
      digitLowPairs q D * (D.card ^ 2) ^ k + digitEdgePairs q D * digitPrefixTotal q D k :=
  digitPrefixTotal_succ hD k

/-- `k = 0`, for every radix and alphabet. -/
example (q : ℕ) (D : Finset ℕ) : digitPrefixTotal q D 0 = 1 := digitPrefixTotal_zero q D

/-- The empty alphabet: `T(0) = 1` and `T(k+1) = 0`, also read off the recurrence. -/
example (q k : ℕ) :
    digitPrefixTotal q ∅ 0 = 1 ∧ digitPrefixTotal q ∅ (k + 1) = 0 := by
  refine ⟨digitPrefixTotal_zero q ∅, ?_⟩
  rw [digitPrefixTotal_succ (empty_subset _)]
  simp [digitLowPairs, digitEdgePairs]

example (q k : ℕ) : digitPrefixTotal q ∅ (k + 1) = 0 := digitPrefixTotal_empty_succ q k

/-- `(h, u, v)` for the two explicit alphabets. -/
example : digits19.card = 7 ∧ digitLowPairs 19 digits19 = 39 ∧ digitEdgePairs 19 digits19 = 4 :=
  ⟨digits19_card, digits19_lowPairs, digits19_edgePairs⟩

example : digits71.card = 16 ∧ digitLowPairs 71 digits71 = 205 ∧
    digitEdgePairs 71 digits71 = 2 :=
  ⟨digits71_card, digits71_lowPairs, digits71_edgePairs⟩

example (k : ℕ) : 15 * digitPrefixTotal 19 digits19 k = 13 * 49 ^ k + 2 * 4 ^ k :=
  digits19_prefixTotal k

example (k : ℕ) : 254 * digitPrefixTotal 71 digits71 k = 205 * 256 ^ k + 49 * 2 ^ k :=
  digits71_prefixTotal k

example : digitPrefixTotal 19 digits19 2 = 2083 := digits19_prefixTotal_two

example : digitPrefixTotal 71 digits71 2 = 52894 := digits71_prefixTotal_two

/-- `T₁₉(2) = 2083` again, from the closed form at `k = 2`. -/
example : digitPrefixTotal 19 digits19 2 = 2083 := by
  have h := digits19_prefixTotal 2
  norm_num at h
  omega

/-- `T₁₉(2)` by direct enumeration of the `49²` ordered pairs of two-digit numbers. -/
example : digitPrefixTotal 19 digits19 2 = 2083 := by
  rw [digitPrefixTotal_eq_card]
  decide +kernel

/-- `T₇₁(1) = 205 + 2` by direct enumeration of the `16²` ordered digit pairs. -/
example : digitPrefixTotal 71 digits71 1 = 207 := by
  rw [digitPrefixTotal_eq_card]
  decide +kernel

/-- info: 'ErdosSwarm.Erdos28Windows.digitPrefixTotal_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digitPrefixTotal_succ

/-- info: 'ErdosSwarm.Erdos28Windows.digitPrefixTotal_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digitPrefixTotal_zero

/-- info: 'ErdosSwarm.Erdos28Windows.digitPrefixTotal_empty_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digitPrefixTotal_empty_succ

/-- info: 'ErdosSwarm.Erdos28Windows.digitPrefixTotal_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digitPrefixTotal_eq_card

/-- info: 'ErdosSwarm.Erdos28Windows.card_digitBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_digitBlock

/-- info: 'ErdosSwarm.Erdos28Windows.digits19_prefixTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digits19_prefixTotal

/-- info: 'ErdosSwarm.Erdos28Windows.digits71_prefixTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digits71_prefixTotal

/-- info: 'ErdosSwarm.Erdos28Windows.digits19_prefixTotal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digits19_prefixTotal_two

/-- info: 'ErdosSwarm.Erdos28Windows.digits71_prefixTotal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digits71_prefixTotal_two
