import ErdosSwarm

/-! Check the exact digit recurrence, both word states, and ordinary radix-19
counts in a window where carries contribute. -/

open AdditiveCombinatorics Finset ErdosSwarm.Erdos28Windows

example {q : ℕ} {D : Finset ℕ} (hq : 0 < q) (hD : D ⊆ range q) (k t r : ℕ) (hr : r < q) :
    sumRep (digitBlock q D (k + 1) : Set ℕ) (q * t + r) =
      sumRep (D : Set ℕ) r * sumRep (digitBlock q D k : Set ℕ) t +
      (if t = 0 then 0 else sumRep (D : Set ℕ) (q + r) *
        sumRep (digitBlock q D k : Set ℕ) (t - 1)) :=
  sumRep_digitBlock_succ_eq hq hD k t r hr

example {q : ℕ} {D : Finset ℕ} (hq : 0 < q) (hD : D ⊆ range q)
    (w : List ℕ) (hw : ∀ r ∈ w, r < q) :
    digitCarryCounts q D w =
      (sumRep (digitBlock q D w.length : Set ℕ) (Nat.ofDigits q w),
       if Nat.ofDigits q w = 0 then 0 else
         sumRep (digitBlock q D w.length : Set ℕ) (Nat.ofDigits q w - 1)) :=
  digitCarryCounts_eq hq hD w hw

-- The first state includes every independent no-carry choice from the digit-product bound.
example {q : ℕ} {D : Finset ℕ} (hq : 0 < q) (hD : D ⊆ range q)
    (w : List ℕ) (hw : ∀ r ∈ w, r < q) :
    (w.map (sumRep (D : Set ℕ))).prod ≤ (digitCarryCounts q D w).1 := by
  rw [digitCarryCounts_eq hq hD w hw]
  exact prod_sumRep_le_sumRep_digitBlock hD w

example (q : ℕ) (D : Finset ℕ) : digitCarryCounts q D [] = (1, 0) := rfl

-- The all-zero word has no predecessor. An empty alphabet has no nonempty representation.
example : digitCarryCounts 19 digits19 [0, 0] = (1, 0) ∧
    digitCarryCounts 19 ∅ [0] = (0, 0) := by decide +kernel

-- The pair (10,10) has low digit 1, but the zero upper target cannot absorb its carry.
example : cnt digits19 20 = 1 ∧ digitCarryCounts 19 digits19 [1, 0] = (2, 1) := by
  decide +kernel

-- In binary the low zero digit allows the pair (1,1) to carry into the next place.
example : digitCarryCounts 2 {0, 1} [0, 1] = (3, 2) := by decide +kernel

private theorem counts19 (w : List ℕ) (hw : ∀ r ∈ w, r < 19) :
    sumRep (digitBlock 19 digits19 w.length : Set ℕ) (Nat.ofDigits 19 w) =
      (digitCarryCounts 19 digits19 w).1 :=
  (congrArg Prod.fst (digitCarryCounts_eq (by decide) digits19_subset w hw)).symm

-- The two nonzero terms at 77 count eight no-carry pairs and two more with a carry.
example : cnt digits19 1 * cnt digits19 4 = 8 ∧ cnt digits19 20 * cnt digits19 3 = 2 := by
  decide +kernel

example : sumRep (digitBlock 19 digits19 2 : Set ℕ) 77 = 10 :=
  (counts19 [1, 4] (by norm_num)).trans (by decide +kernel)

example : sumRep (digitBlock 19 digits19 2 : Set ℕ) 80 = 16 :=
  (counts19 [4, 4] (by norm_num)).trans (by decide +kernel)

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_digitBlock_succ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumRep_digitBlock_succ_eq

/-- info: 'ErdosSwarm.Erdos28Windows.digitCarryCounts_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digitCarryCounts_eq
