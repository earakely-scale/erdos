import ErdosSwarm

/-! # Root-import checks for the finite-mesh bound for Erdős problem 28 -/

open ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

-- The count uses strict cutoffs, including the first block when 0 belongs to A.
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (q m : ℕ) :
    2 * (q * m) ≤ (∑ j ∈ range q,
      ((A ∩ Set.Iio ((j + 1) * m)).ncard - (A ∩ Set.Iio (j * m)).ncard) *
        (A ∩ Set.Iio ((q - j) * m)).ncard) +
      (A ∩ Set.Iio (q * m)).ncard + 2 * (A + A)ᶜ.ncard :=
  finite_mesh_bound A hA q m

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (q : ℕ) :
    0 ≤ 2 * (A + A)ᶜ.ncard := by
  simpa only [Nat.mul_zero, prefixCount_zero, sum_const_zero, Nat.zero_add] using
    finite_mesh_bound A hA q 0

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c)
    (h : c ^ 2 * (∑ j ∈ range q, (Real.sqrt (j + 1) - Real.sqrt j) *
      Real.sqrt (q - j : ℕ)) < 2 * q) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < ((A ∩ Set.Iio n).ncard : ℝ) :=
  frequently_prefixCount_gt_of_mesh A hA hq hc h

example : meshCoeff 4 = 2 + 2 * Real.sqrt 6 - 2 * Real.sqrt 3 := meshCoeff_four

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∃ᶠ n : ℕ in atTop, (3 / 2 : ℝ) * Real.sqrt n < ((A ∩ Set.Iio n).ncard : ℝ) :=
  frequently_three_halves_sqrt_lt_prefixCount A hA

#print axioms finite_mesh_bound
#print axioms frequently_prefixCount_gt_of_mesh
#print axioms meshCoeff_four
#print axioms frequently_three_halves_sqrt_lt_prefixCount
