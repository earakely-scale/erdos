import ErdosSwarm

/-! Boundary cases and finite checks for the digit-basis enumeration. -/

open Finset ErdosSwarm.Erdos28Windows

example (q C : ℕ) (D : Finset ℕ) : D ∈ digitBases q C ↔
    D ⊆ range q ∧ (∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) ∧
      ∀ r < q, (digitResiduePairs q D r).card ≤ C :=
  mem_digitBases_iff

example (C : ℕ) : digitBases 0 C = [∅] := rfl

example : digitBases 1 0 = [] := by decide +kernel

example : digitBases 1 1 = [{0}] := by decide +kernel

-- The ordinary counts of 0, 1, 2, 3 are 1, 2, 1, 2. Modulo four,
-- the pairs (1,3) and (3,1) join (0,0) in residue zero.
example : ({0, 1, 3} : Finset ℕ) ∉ digitBases 4 2 := by decide +kernel

example : digits19 ∈ digitBases 19 4 := by decide +kernel

/-- info: 'ErdosSwarm.Erdos28Windows.mem_digitBases_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_digitBases_iff
