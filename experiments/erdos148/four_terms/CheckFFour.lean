import ErdosSwarm

/-!
# Check: Erdős #148, `F 4 = 6` (step 2)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos148/four_terms/CheckFFour.lean`
-/

-- `F_four`, restated with FC's `F`.
example : Erdos148.F 4 = 6 := ErdosSwarm.Erdos148.F_four

-- The same count with FC's set written out literally.
example : {S : Finset ℕ | S.card = 4 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard = 6 :=
  ErdosSwarm.Erdos148.F_four

-- The set itself: exactly the six listed sets.
example : {S : Finset ℕ | S.card = 4 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} =
    ↑({{2, 3, 7, 42}, {2, 3, 8, 24}, {2, 3, 9, 18}, {2, 3, 10, 15}, {2, 4, 5, 20},
      {2, 4, 6, 12}} : Finset (Finset ℕ)) :=
  ErdosSwarm.Erdos148.fourTerm_set_eq

-- The six listed sets are distinct, so the count is 6 and not less.
example : ErdosSwarm.Erdos148.fourTermSets.card = 6 := by decide

-- A near miss is not in the set: `{2, 3, 7, 43}` has 4 elements, avoids 0, but its sum is not 1.
example : {2, 3, 7, 43} ∉
    {S : Finset ℕ | S.card = 4 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} := by
  rw [ErdosSwarm.Erdos148.fourTerm_set_eq]
  decide

/-- info: 'ErdosSwarm.Erdos148.F_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos148.F_four

/--
info: 'ErdosSwarm.Erdos148.fourTerm_set_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos148.fourTerm_set_eq
