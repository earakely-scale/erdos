import ErdosSwarm.Erdos28MeshLimit

/-!
# Dense prefixes at fixed mesh endpoints for Erdős problem 28

For a cofinite additive basis, every coefficient below `√(8/π)` admits a fixed
mesh whose square-root envelope fails at one of its endpoints for every
sufficiently large block width. For the coefficient `3/2`, the endpoints
`m, 2m, 3m` suffice.
-/

open Filter Finset
open scoped Pointwise

namespace ErdosSwarm.Erdos28

/-- The mesh size depends only on the coefficient. For each cofinite additive
basis it gives a dense endpoint at every sufficiently large block width. -/
theorem exists_mesh_eventually_prefixCount_gt_of_lt_sqrt {c : ℝ} (hc : 0 ≤ c)
    (hlt : c < Real.sqrt (8 / Real.pi)) :
    ∃ q : ℕ, 0 < q ∧ ∀ (A : Set ℕ), (A + A)ᶜ.Finite →
      ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
        c * Real.sqrt (j * m : ℕ) < (prefixCount A (j * m) : ℝ) := by
  obtain ⟨q, hq, hmesh⟩ := exists_meshCoeff_lt ((Real.lt_sqrt hc).mp hlt)
  exact ⟨q, hq, fun A hA => eventually_exists_prefixCount_gt_of_mesh A hA hq hc hmesh⟩

/-- The three-block coefficient before normalization. -/
theorem meshCoeff_three : meshCoeff 3 = 2 + 2 * Real.sqrt 3 - 2 * Real.sqrt 2 := by
  norm_num [meshCoeff, sum_range_succ]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Once the block width is large enough, one of the first three endpoints
contains more than three halves times the square root of its length. -/
theorem eventually_exists_three_halves_prefixCount (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧
      (3 / 2 : ℝ) * Real.sqrt (j * m : ℕ) < (prefixCount A (j * m) : ℝ) := by
  apply eventually_exists_prefixCount_gt_of_mesh A hA (by decide) (by norm_num)
  rw [meshCoeff_three]
  have h₃ : Real.sqrt 3 < (26 : ℝ) / 15 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h₂ : (7 : ℝ) / 5 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  norm_num
  linarith

end ErdosSwarm.Erdos28
