import ErdosSwarm

/-!
# Checks for ordinary digit products and their sharp peaks

The mixed word `[1, 4]` reads as `77` in radix `19`. It admits a carry in addition
to the ordinary digit choices. The constant words attain the cap at each tested length.
-/

open AdditiveCombinatorics Finset ErdosSwarm.Erdos28Windows

example {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (w : List ℕ) :
    (w.map (sumRep (D : Set ℕ))).prod ≤
      sumRep (digitBlock q D w.length : Set ℕ) (Nat.ofDigits q w) :=
  prod_sumRep_le_sumRep_digitBlock hD w

example {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (w : List ℕ) :
    (w.map (sumRep (D : Set ℕ))).prod ≤
      sumRep (digitBlock q D w.length : Set ℕ) (w.foldr (fun r n => q * n + r) 0) := by
  simpa only [Nat.ofDigits_eq_foldr, Nat.cast_id, add_comm] using
    prod_sumRep_le_sumRep_digitBlock hD w

example (k : ℕ) :
    Nat.ofDigits 19 (List.replicate k 4) < 19 ^ k ∧
      sumRep (digitBlock 19 digits19 k : Set ℕ) (Nat.ofDigits 19 (List.replicate k 4)) = 4 ^ k :=
  digits19_replicate_four_peak k

example (k : ℕ) :
    Nat.ofDigits 71 (List.replicate k 8) < 71 ^ k ∧
      sumRep (digitBlock 71 digits71 k : Set ℕ) (Nat.ofDigits 71 (List.replicate k 8)) = 6 ^ k :=
  digits71_replicate_eight_peak k

example (q : ℕ) (D : Finset ℕ) :
    sumRep (digitBlock q D 0 : Set ℕ) (Nat.ofDigits q []) = 1 := by
  rw [← cnt_eq_sumRep]
  simp [digitBlock, cnt, filter_singleton]

example : sumRep (digitBlock 19 digits19 1 : Set ℕ) 4 = 4 ∧
    sumRep (digitBlock 71 digits71 1 : Set ℕ) 8 = 6 :=
  ⟨(digits19_replicate_four_peak 1).2, (digits71_replicate_eight_peak 1).2⟩

example : Nat.ofDigits 19 [4, 4] = 80 ∧ sumRep (digitBlock 19 digits19 2 : Set ℕ) 80 = 16 := by
  rw [← cnt_eq_sumRep]
  decide +kernel

example : Nat.ofDigits 71 [8, 8] = 576 ∧ sumRep (digitBlock 71 digits71 2 : Set ℕ) 576 = 36 := by
  rw [← cnt_eq_sumRep]
  decide +kernel

example : Nat.ofDigits 19 [1, 4] = 77 ∧ cnt digits19 1 * cnt digits19 4 = 8 ∧
    cnt (digitBlock 19 digits19 2) 77 = 10 := by
  decide +kernel

/-- info: 'ErdosSwarm.Erdos28Windows.prod_sumRep_le_sumRep_digitBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_sumRep_le_sumRep_digitBlock

/-- info: 'ErdosSwarm.Erdos28Windows.digits19_replicate_four_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digits19_replicate_four_peak

/-- info: 'ErdosSwarm.Erdos28Windows.digits71_replicate_eight_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms digits71_replicate_eight_peak
