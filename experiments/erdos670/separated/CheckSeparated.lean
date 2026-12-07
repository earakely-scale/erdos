import ErdosSwarm

/-!
# Check: Erdős #670 starter, `ErdosSwarm.Erdos670.card_le_max'_of_separated`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos670/separated/CheckSeparated.lean`
-/

-- The statement, token for token as in the task body.
example (S : Finset ℝ) (hS : S.Nonempty) (h1 : ∀ x ∈ S, 1 ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) : (S.card : ℝ) ≤ S.max' hS :=
  ErdosSwarm.Erdos670.card_le_max'_of_separated S hS h1 hsep

-- Instance: S = {1, 2, 3.5} has three elements, each ≥ 1 and pairwise ≥ 1 apart,
-- so 3 ≤ max' S, and max' S = 3.5.
example : ((({1, 2, 3.5} : Finset ℝ)).card : ℝ) ≤
    ({1, 2, 3.5} : Finset ℝ).max' (by simp) := by
  apply ErdosSwarm.Erdos670.card_le_max'_of_separated
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | norm_num [abs_of_nonneg, abs_of_nonpos]

-- The same instance in numbers: (3 : ℝ) ≤ 3.5.
example : (3 : ℝ) ≤ 3.5 := by
  have h := ErdosSwarm.Erdos670.card_le_max'_of_separated ({1, 2, 3.5} : Finset ℝ) (by simp)
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num)
    (by
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | norm_num [abs_of_nonneg, abs_of_nonpos])
  have hcard : ({1, 2, 3.5} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  have hmax : ({1, 2, 3.5} : Finset ℝ).max' (by simp) = 3.5 := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    · exact Finset.le_max' _ _ (by simp)
  rw [hcard, hmax] at h
  exact_mod_cast h

#print axioms ErdosSwarm.Erdos670.card_le_max'_of_separated
