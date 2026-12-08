import ErdosSwarm

/-! # Finite complex prefix estimates for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Finset
open scoped Pointwise

local notation "M(" A "," X ")" => (∑ s ∈ range X, sumRep A s : ℕ)

open scoped Classical in
example (A : Set ℕ) (X : ℕ) :
    (∑ s ∈ range X, |(sumRep A s : ℝ) - 2|) + 2 * X =
      (M(A,X) : ℝ) + 4 * ((range X).filter (· ∉ A + A)).card +
        2 * ((range X).filter (fun s => sumRep A s = 1)).card := by
  simpa only [sumRepDiscrepancy, sumRep_eq_zero_iff_not_mem_add] using
    sumRepDiscrepancy_add_two_mul A X

open scoped Classical in
example (A : Set ℕ) (N : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(∑ a ∈ (range N).filter (· ∈ A), z ^ a) ^ 2 - 2 * ∑ s ∈ range N, z ^ s‖ ≤
      (∑ s ∈ range N, |(sumRep A s : ℝ) - 2|) +
        ((M(A,2 * N) : ℝ) - M(A,N)) * ‖z‖ ^ N := by
  have hm : M(A,N) ≤ M(A,2 * N) := sum_le_sum_of_subset (range_mono (by omega))
  simpa only [basisPrefixSum, sumRepDiscrepancy, Nat.cast_sub hm] using
    norm_basisPrefixSum_sq_sub_geom_le A N z hz

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (N X : ℕ) (hNX : 2 * N ≤ X)
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖basisPrefixSum A N z ^ 2 - 2 * ∑ s ∈ range N, z ^ s‖ ≤
      (M(A,X) : ℝ) - 2 * X + 4 * ((A + A)ᶜ.ncard : ℝ) +
        2 * Real.sqrt M(A,X) + M(A,X) * ‖z‖ ^ N :=
  norm_basisPrefixSum_sq_sub_geom_le_of_cofinite A hA N X hNX z hz

-- The empty prefix also covers the boundary case 0^0 in the tail bound.
example (A : Set ℕ) :
    ‖basisPrefixSum A 0 0 ^ 2 - 2 * ∑ s ∈ range 0, (0 : ℂ) ^ s‖ = 0 ∧
      sumRepDiscrepancy A 0 + ((M(A,2 * 0) - M(A,0) : ℕ) : ℝ) * ‖(0 : ℂ)‖ ^ 0 = 0 := by
  simp [basisPrefixSum, sumRepDiscrepancy]

private def pair : Finset ℕ := {0, 1}

private theorem pair_error (z : ℂ) :
    basisPrefixSum (pair : Set ℕ) 2 z ^ 2 - 2 * ∑ s ∈ range 2, z ^ s = z ^ 2 - 1 := by
  simp [basisPrefixSum, sum_filter, sum_range_succ, pair]
  ring

private theorem pair_data : sumRepDiscrepancy (pair : Set ℕ) 2 = 1 ∧
    M((pair : Set ℕ),4) - M((pair : Set ℕ),2) = 1 := by
  have h : sumRep (pair : Set ℕ) 0 = 1 ∧ sumRep (pair : Set ℕ) 1 = 2 ∧
      M((pair : Set ℕ),4) - M((pair : Set ℕ),2) = 1 := by
    simp_rw [sumRep_eq_twice_strictSumCount]
    decide
  exact ⟨by norm_num [sumRepDiscrepancy, sum_range_succ, h.1, h.2.1, -sumRep_def], h.2.2⟩

-- At the three real arguments 0, 1, −1 the errors have norms 1, 0, 0.
example :
    ‖basisPrefixSum (pair : Set ℕ) 2 0 ^ 2 - 2 * ∑ s ∈ range 2, (0 : ℂ) ^ s‖ = 1 ∧
    ‖basisPrefixSum (pair : Set ℕ) 2 1 ^ 2 - 2 * ∑ s ∈ range 2, (1 : ℂ) ^ s‖ = 0 ∧
    ‖basisPrefixSum (pair : Set ℕ) 2 (-1) ^ 2 - 2 * ∑ s ∈ range 2, (-1 : ℂ) ^ s‖ = 0 := by
  rw [pair_error, pair_error, pair_error]
  norm_num

-- The single tail pair (1,1) contributes i² = −1, in the same direction as
-- the deficit at zero. The sharp bound is attained with both terms nonzero.
example : ‖basisPrefixSum (pair : Set ℕ) 2 Complex.I ^ 2 -
      2 * ∑ s ∈ range 2, Complex.I ^ s‖ =
      sumRepDiscrepancy (pair : Set ℕ) 2 +
        ((M((pair : Set ℕ),4) - M((pair : Set ℕ),2) : ℕ) : ℝ) * ‖Complex.I‖ ^ 2 := by
  rw [pair_error, Complex.I_sq, pair_data.1, pair_data.2]
  norm_num [show (-1 : ℂ) - 1 = -2 by norm_num]

-- At radius 1/2 the degree-two tail contributes exactly 1/4.
example : ‖basisPrefixSum (pair : Set ℕ) 2 (Complex.I / 2) ^ 2 -
      2 * ∑ s ∈ range 2, (Complex.I / 2) ^ s‖ = 5 / 4 ∧
    sumRepDiscrepancy (pair : Set ℕ) 2 +
      ((M((pair : Set ℕ),4) - M((pair : Set ℕ),2) : ℕ) : ℝ) * ‖Complex.I / 2‖ ^ 2 = 5 / 4 := by
  rw [pair_error, div_pow, Complex.I_sq, pair_data.1, pair_data.2]
  norm_num [show (-1 : ℂ) / 2 ^ 2 - 1 = -(5 / 4) by norm_num, norm_div]

#print axioms sumRepDiscrepancy_add_two_mul
#print axioms norm_basisPrefixSum_sq_sub_geom_le
#print axioms norm_basisPrefixSum_sq_sub_geom_le_of_cofinite
