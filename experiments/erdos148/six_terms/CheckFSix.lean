import ErdosSwarm

/-!
# Check: Erdős #148, `F 6 = 2320` (step 4)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos148/six_terms/CheckFSix.lean`
-/

open ErdosSwarm.Erdos148

-- `F_six`, restated with FC's `F`.
example : Erdos148.F 6 = 2320 := F_six

-- The same count with FC's set written out literally.
example : {S : Finset ℕ | S.card = 6 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}.ncard = 2320 := F_six

-- The new route without keys reproduces the accepted `F 4 = 6` and step 3's `F 5 = 72`.
example : Erdos148.F 4 = 6 :=
  (F_eq_length_of_sound 4 (by decide +kernel)).trans (by decide +kernel)

example : Erdos148.F 5 = 72 :=
  (F_eq_length_of_sound 5 (by decide +kernel)).trans (by decide +kernel)

-- The search never repeats a list, for any `k`, `p`, `q`, `m`.
example (k p q m : ℕ) : (sols k p q m).Nodup := sols_nodup k p q m

-- The first list of the search for `k = 6` is the Sylvester list.
example : (sols 6 1 1 0).head? = some [2, 3, 7, 43, 1807, 3263442] := by decide +kernel

-- Direct witnesses in FC's set: the Sylvester list and the last list `3, 4, 6, 10, 12, 15`.
example : ({2, 3, 7, 43, 1807, 3263442} : Finset ℕ) ∈
    {S : Finset ℕ | S.card = 6 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} := by
  refine ⟨by decide, by decide, ?_⟩
  simp [Finset.sum_insert]
  norm_num

example : ({3, 4, 6, 10, 12, 15} : Finset ℕ) ∈
    {S : Finset ℕ | S.card = 6 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} := by
  refine ⟨by decide, by decide, ?_⟩
  simp [Finset.sum_insert]
  norm_num

-- A near miss: `{2, 3, 7, 43, 1807, 3263443}` is not a solution.
example : ({2, 3, 7, 43, 1807, 3263443} : Finset ℕ) ∉
    {S : Finset ℕ | S.card = 6 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} := by
  rintro ⟨-, -, h⟩
  simp [Finset.sum_insert] at h
  norm_num at h

/-- info: 'ErdosSwarm.Erdos148.F_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms F_six

/-- info: 'ErdosSwarm.Erdos148.sols_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sols_nodup

/-- info: 'ErdosSwarm.Erdos148.F_eq_length_of_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms F_eq_length_of_sound
