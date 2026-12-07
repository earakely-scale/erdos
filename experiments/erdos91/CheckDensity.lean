import ErdosSwarm

/-! Root-import statements and small square grids for the density-one result on Erdős #91. -/

open ErdosSwarm.Erdos91 EuclideanGeometry Filter
open _root_.Erdos91 (IsOptimal UniqueMinimizer DilationEquivSimilar)
open scoped Topology

example : {m : ℕ | ∃ a b : ℕ, m = a ^ 2 + b ^ 2}.HasDensity 0 :=
  hasDensity_zero_sumsOfTwoSquares

example (t : ℕ) : minimalDistinctDistances ℝ² ((t + 1) ^ 2) ≤
    ({m : ℕ | ∃ a b : ℕ, m = a ^ 2 + b ^ 2} ∩ Set.Icc 1 (2 * t ^ 2)).ncard :=
  minimalDistinctDistances_square_grid_le t

example (n : ℕ) : minimalDistinctDistances ℝ² n ≤
    ({m : ℕ | ∃ a b : ℕ, m = a ^ 2 + b ^ 2} ∩ Set.Iio (2 * n)).ncard :=
  minimalDistinctDistances_le_sumsOfTwoSquares n

example : Tendsto (fun n : ℕ => (minimalDistinctDistances ℝ² n : ℝ) / n) atTop (𝓝 0) :=
  tendsto_minimalDistinctDistances_div

example : {n : ℕ | UniqueMinimizer n}.HasDensity 0 := hasDensity_zero_uniqueMinimizer

example : {n : ℕ | ¬UniqueMinimizer n}.HasDensity 1 := hasDensity_one_not_uniqueMinimizer

example : {n : ℕ | ∃ A B : Finset ℝ²,
    IsOptimal A n ∧ IsOptimal B n ∧ ¬DilationEquivSimilar A B}.HasDensity 1 := by
  simpa only [UniqueMinimizer, Classical.not_forall, exists_prop] using
    hasDensity_one_not_uniqueMinimizer

example : minimalDistinctDistances ℝ² 0 = 0 := by
  simpa using minimalDistinctDistances_le_sumsOfTwoSquares 0

example : minimalDistinctDistances ℝ² 1 = 0 := by
  simpa using minimalDistinctDistances_square_grid_le 0

example (k : ℕ) : minimalDistinctDistances ℝ² (k ^ 2) ≤
    (sumsOfTwoSquares ∩ Set.Icc 1 (2 * (k - 1) ^ 2)).ncard := by
  cases k with
  | zero => simpa using minimalDistinctDistances_le_sumsOfTwoSquares 0
  | succ t => simpa using minimalDistinctDistances_square_grid_le t

private lemma small_squares : sumsOfTwoSquares ∩ Set.Icc 1 8 = ({1, 2, 4, 5, 8} : Set ℕ) := by
  ext m
  constructor
  · rintro ⟨⟨a, b, rfl⟩, hlo, hhi⟩
    have bound (v : ℕ) (hv : v ^ 2 ≤ 8) : v ≤ 2 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 3 ≤ v by omega) 2
      omega
    have ha := bound a (by omega)
    have hb := bound b (by omega)
    interval_cases a <;> interval_cases b <;> norm_num at *
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, 1, rfl⟩, by decide⟩
    · exact ⟨⟨1, 1, rfl⟩, by decide⟩
    · exact ⟨⟨0, 2, rfl⟩, by decide⟩
    · exact ⟨⟨1, 2, rfl⟩, by decide⟩
    · exact ⟨⟨2, 2, rfl⟩, by decide⟩

example : minimalDistinctDistances ℝ² 9 ≤ 5 := by
  have h := minimalDistinctDistances_square_grid_le 2
  norm_num at h
  rw [small_squares] at h
  norm_num [Set.ncard_insert_of_notMem] at h
  exact h

#print axioms hasDensity_zero_sumsOfTwoSquares
#print axioms minimalDistinctDistances_square_grid_le
#print axioms minimalDistinctDistances_le_sumsOfTwoSquares
#print axioms tendsto_minimalDistinctDistances_div
#print axioms hasDensity_zero_uniqueMinimizer
#print axioms hasDensity_one_not_uniqueMinimizer
