import ErdosSwarm

/-! Root-import checks for the four-adic moments of the digital basis. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Topology

example (k : ℕ) :
    (∑ n ∈ range (4 ^ (k + 1)), sumRep digitalBasis n) + 4 * 2 ^ (k + 1) = 15 * 4 ^ k + 1 :=
  sum_sumRep_digitalBasis_pow_four_succ k

example : Tendsto (fun k : ℕ =>
    (∑ n ∈ range (4 ^ k), sumRep digitalBasis n : ℕ) / (4 : ℝ) ^ k) atTop (𝓝 (15 / 4)) :=
  tendsto_mean_sumRep_digitalBasis_pow_four

example (k : ℕ) : 6 ^ k ≤ ∑ n ∈ range (4 ^ k), sumRep digitalBasis n ^ 2 :=
  six_pow_le_sum_sumRep_digitalBasis_sq k

example : Tendsto (fun k : ℕ =>
    (∑ n ∈ range (4 ^ k), sumRep digitalBasis n ^ 2 : ℕ) / (4 : ℝ) ^ k) atTop atTop :=
  tendsto_mean_sq_sumRep_digitalBasis_pow_four

example : (∑ n ∈ range 4, sumRep digitalBasis n) = 8 := by
  have h : (∑ n ∈ range 4, sumRep digitalBasis n) + 8 = 16 :=
    sum_sumRep_digitalBasis_pow_four_succ 0
  omega

example : (∑ n ∈ range 16, sumRep digitalBasis n) = 45 := by
  have h : (∑ n ∈ range 16, sumRep digitalBasis n) + 16 = 61 :=
    sum_sumRep_digitalBasis_pow_four_succ 1
  omega

#print axioms sum_sumRep_digitalBasis_pow_four_succ
#print axioms tendsto_mean_sumRep_digitalBasis_pow_four
#print axioms six_pow_le_sum_sumRep_digitalBasis_sq
#print axioms tendsto_mean_sq_sumRep_digitalBasis_pow_four
