import ErdosSwarm

/-!
# Check: Erdős #148, `F 5 = 72` (step 3)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos148/five_terms/CheckFFive.lean`
-/

open ErdosSwarm.Erdos148

-- `F_five`, restated with FC's `F`.
example : Erdos148.F 5 = 72 := F_five

-- The same count with FC's set written out literally.
example : {S : Finset ℕ | S.card = 5 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard = 72 := F_five

-- The search reproduces the accepted small values `F 3 = 1` and `F 4 = 6`.
example : Erdos148.F 3 = 1 := by
  rw [F_eq_length 3 (by decide +kernel) (by decide +kernel)]
  decide +kernel

example : Erdos148.F 4 = 6 := by
  rw [F_eq_length 4 (by decide +kernel) (by decide +kernel)]
  decide +kernel

-- The search for `k = 4` lists the six accepted solutions, in order.
example : sols 4 1 1 0 =
    [[2, 3, 7, 42], [2, 3, 8, 24], [2, 3, 9, 18], [2, 3, 10, 15], [2, 4, 5, 20], [2, 4, 6, 12]] := by
  decide +kernel

-- The search for `k = 5` has `72` lists; the first, the last and the Sylvester list.
example : (sols 5 1 1 0).length = 72 := by decide +kernel
example : (sols 5 1 1 0).head? = some [2, 3, 7, 43, 1806] := by decide +kernel
example : (sols 5 1 1 0).getLast? = some [3, 4, 5, 6, 20] := by decide +kernel

-- Direct witnesses in FC's set.
example : ({2, 3, 7, 43, 1806} : Finset ℕ) ∈
    {S : Finset ℕ | S.card = 5 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} := by
  refine ⟨by decide, by decide, ?_⟩
  simp [Finset.sum_insert]
  norm_num

example : ({3, 4, 5, 6, 20} : Finset ℕ) ∈
    {S : Finset ℕ | S.card = 5 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} := by
  refine ⟨by decide, by decide, ?_⟩
  simp [Finset.sum_insert]
  norm_num

-- A near miss: `{2, 3, 7, 43, 1807}` is not a solution.
example : ({2, 3, 7, 43, 1807} : Finset ℕ) ∉
    {S : Finset ℕ | S.card = 5 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} := by
  rintro ⟨-, -, h⟩
  simp [Finset.sum_insert] at h
  norm_num at h

-- The soundness lemma, restated.
example (k p q m : ℕ) (S : Finset ℕ) (hq : 0 < q) (hS : S.card = k) (hm : ∀ n ∈ S, m < n)
    (hsum : ∑ n ∈ S, (1 : ℚ) / n = p / q) : ∃ l ∈ sols k p q m, l.toFinset = S :=
  mem_sols k p q m S hq hS hm hsum

/-- info: 'ErdosSwarm.Erdos148.F_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms F_five

/-- info: 'ErdosSwarm.Erdos148.mem_sols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_sols

/--
info: 'ErdosSwarm.Erdos148.F_eq_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms F_eq_length
