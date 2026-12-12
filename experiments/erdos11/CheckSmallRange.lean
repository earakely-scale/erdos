import ErdosSwarm

/-!
# Checks for the finite range of Erdős Problem 11

Specialize the upstream statement to `n < 4096` and check squarefreeness at
the unit, at the remainder of `849 - 2 ^ 5`, and at the nonsquarefree input 12.
-/

open ErdosSwarm.Erdos11.SmallRange

example (n : ℕ) (hn : Odd n) (h : n < 4096) (hn' : 1 < n) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l :=
  finite_bound_4096 n hn h hn'

example (n : ℕ) (h : n < 4096) :
    type_of% (_root_.Erdos11.erdos_11.variants.finite_bound1 n) :=
  fun hn _ hn' => finite_bound_4096 n hn h hn'

example : Squarefree (1 : ℕ) := squarefree_of_sqfreeB (by decide +kernel)

example : Squarefree (817 : ℕ) ∧ (849 : ℕ) = 817 + 2 ^ 5 :=
  ⟨squarefree_of_sqfreeB (by decide +kernel), by decide⟩

example : sqfreeB 12 = false := by decide +kernel

/-- info: 'ErdosSwarm.Erdos11.SmallRange.squarefree_of_sqfreeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squarefree_of_sqfreeB

/-- info: 'ErdosSwarm.Erdos11.SmallRange.finite_bound_4096' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finite_bound_4096
