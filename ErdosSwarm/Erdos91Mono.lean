import FormalConjectures.ErdosProblems.«91»

/-!
# Monotonicity of the planar distinct-distance minimum

Every point count has a minimizer because the attainable distance counts form a nonempty
set of natural numbers. Taking a subset of a minimizer can only remove distances.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- Some planar set of `n` points attains the minimum number of distinct distances. -/
theorem exists_isOptimal (n : ℕ) : ∃ A : Finset ℝ², IsOptimal A n := by
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq ℝ² n
  have h : {d : ℕ | ∃ B : Finset ℝ², B.card = n ∧ distinctDistances B = d}.Nonempty :=
    ⟨distinctDistances A, A, hA, rfl⟩
  exact Nat.sInf_mem h

/-- Any `m`-point subset of an optimal `n`-point set witnesses this inequality for `m ≤ n`. -/
theorem minimalDistinctDistances_mono : Monotone (minimalDistinctDistances ℝ²) := by
  intro m n hmn
  obtain ⟨B, hB⟩ := exists_isOptimal n
  obtain ⟨A, hAB, hA⟩ := Finset.exists_subset_card_eq (hmn.trans_eq hB.1.symm)
  calc
    minimalDistinctDistances ℝ² m ≤ distinctDistances A := Nat.sInf_le ⟨A, hA, rfl⟩
    _ ≤ distinctDistances B :=
      Finset.card_le_card (Finset.image_subset_image (Finset.offDiag_mono hAB))
    _ = minimalDistinctDistances ℝ² n := hB.2

/-- The minimum number of distinct distances is nondecreasing at each successor. -/
theorem minimalDistinctDistances_le_succ (n : ℕ) :
    minimalDistinctDistances ℝ² n ≤ minimalDistinctDistances ℝ² (n + 1) :=
  minimalDistinctDistances_mono (Nat.le_succ n)

end ErdosSwarm.Erdos91
