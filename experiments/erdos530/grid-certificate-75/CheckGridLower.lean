import ErdosSwarm

/-! Public grid bounds and rejection checks for the 74/75 certificate. -/

open ErdosSwarm.Erdos530Gap75 GridData75 GridCoverage75

example : ∃ P : Allocation, GridLower P := grid_lower

example : GridLower alloc32 := gridLower_alloc32

example (i : ℕ) (hi : i ≤ 512) :
    NumberedLower alloc32 512 i ∧ NumberedLower alloc32 512 (512 - i : ℕ) :=
  ⟨numberedLower_alloc32 512 i hi le_rfl,
   numberedLower_alloc32 512 (512 - i) (Nat.sub_le ..) le_rfl⟩

-- Removing the first batch leaves an uncovered placement in the first row.
example : covers 0 8 (unionBits Batch.mask r0p0.tail) = false := by decide +kernel

-- An admissible level of one fails the numerical inequality on the first rectangle.
example : checkPart profiles0 [⟨{ w0 with level := 1 }, [⟨0, 0, 0, 8⟩]⟩] = false := by
  decide +kernel

#print axioms grid_lower
