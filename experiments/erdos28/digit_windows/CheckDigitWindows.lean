import ErdosSwarm

/-! Check the digit-block bounds and their application to base-four sums with carries. -/

open AdditiveCombinatorics Finset ErdosSwarm.Erdos28Windows

section

variable {q C : ℕ} {D : Finset ℕ} (hq : 0 < q) (hD : D ⊆ range q)
  (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r)
  (hcap : ∀ r < q, (digitResiduePairs q D r).card ≤ C)

example (k : ℕ) : digitBlock q D k ⊆ range (q ^ k) := digitBlock_subset_range hD k

example {k n : ℕ} (hn : n < q ^ k) : 1 ≤ sumRep (digitBlock q D k : Set ℕ) n :=
  one_le_sumRep_digitBlock hq hcover hn

example (k n : ℕ) : sumRep (digitBlock q D k : Set ℕ) n ≤ C ^ k :=
  sumRep_digitBlock_le hq hD hcap k n

example (k : ℕ) : Feasible 0 (C ^ k) (q ^ k - 1) := feasible_digitBlock hq hD hcover hcap k

end

private def digits : Finset ℕ := {0, 1, 2}

example : digitBlock 4 digits 0 = {0} := rfl

example : cnt (digitBlock 4 digits 0) 0 = 1 ∧ cnt (digitBlock 4 digits 0) 1 = 0 := by
  decide +kernel

-- At 4, (2,2) carries while (0,4) and (4,0) do not.
example : cnt (digitBlock 4 digits 2) 4 = 3 := by decide +kernel

-- The bound 3² is attained. A carry beyond the block still represents 16.
example : cnt (digitBlock 4 digits 2) 10 = 9 ∧ cnt (digitBlock 4 digits 2) 16 = 3 := by
  decide +kernel

example : cnt (digitBlock 4 digits 2) 21 = 0 := by decide +kernel

example : search 0 9 15 = true := by
  apply (search_iff ..).mpr
  exact feasible_digitBlock (q := 4) (D := digits) (C := 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) 2

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_digitBlock_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sumRep_digitBlock_le

/-- info: 'ErdosSwarm.Erdos28Windows.feasible_digitBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms feasible_digitBlock
