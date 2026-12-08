import ErdosSwarm

/-! Root-import checks for the digital basis moments at arbitrary cutoffs. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Topology

example (p X : ℕ) (hp : 0 < p) (hX : 0 < X) :
    (2 + 2 ^ p) ^ Nat.log 4 X ≤ (∑ n ∈ range X, sumRep digitalBasis n ^ p) ∧
      (∑ n ∈ range X, sumRep digitalBasis n ^ p) ≤
        3 * 5 ^ p * (2 + 2 ^ p) * (2 + 2 ^ p) ^ Nat.log 4 X :=
  digitalBasisMoment_bounds p X hp hX

example (p : ℕ) (hp : 0 < p) :
    Tendsto (fun X : ℕ => Real.log (∑ n ∈ range X, sumRep digitalBasis n ^ p : ℕ) / Real.log X)
      atTop (𝓝 (Real.log (2 + 2 ^ p : ℕ) / Real.log 4)) :=
  tendsto_log_digitalBasisMoment_div_log p hp

example (p : ℕ) (hp : 2 ≤ p) :
    Tendsto (fun X : ℕ => ((∑ n ∈ range X, sumRep digitalBasis n ^ p : ℕ) : ℝ) / X)
      atTop atTop :=
  tendsto_digitalBasisMoment_div_atTop p hp

example (X : ℕ) (hX : 0 < X) :
    4 ^ Nat.log 4 X ≤ (∑ n ∈ range X, sumRep digitalBasis n) ∧
      (∑ n ∈ range X, sumRep digitalBasis n) ≤ 60 * 4 ^ Nat.log 4 X := by
  simpa only [digitalBasisMoment, pow_one] using digitalBasisMoment_bounds 1 X (by decide) hX

example (X : ℕ) (hX : 0 < X) :
    6 ^ Nat.log 4 X ≤ (∑ n ∈ range X, sumRep digitalBasis n ^ 2) ∧
      (∑ n ∈ range X, sumRep digitalBasis n ^ 2) ≤ 450 * 6 ^ Nat.log 4 X :=
  digitalBasisMoment_bounds 2 X (by decide) hX

example : Tendsto (fun X : ℕ => Real.log (digitalBasisMoment 1 X) / Real.log X) atTop (𝓝 1) := by
  have h : Real.log (4 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simpa only [pow_one, Nat.reduceAdd, Nat.cast_ofNat, div_self h] using
    tendsto_log_digitalBasisMoment_div_log 1 (by decide)

example : Tendsto (fun X : ℕ => Real.log (digitalBasisMoment 2 X) / Real.log X) atTop
    (𝓝 (Real.log 6 / Real.log 4)) :=
  tendsto_log_digitalBasisMoment_div_log 2 (by decide)

example : Tendsto (fun X : ℕ => (digitalBasisMoment 2 X : ℝ) / X) atTop atTop :=
  tendsto_digitalBasisMoment_div_atTop 2 (by decide)

-- At the first positive cutoff the sole pair is (0, 0).
example (p : ℕ) : digitalBasisMoment p 1 = 1 := by
  classical
  have hz : 0 ∈ digitalBasis := Or.inl (by simp [radixCantor, baseFourDigitsLT])
  simp [digitalBasisMoment, filter_singleton, hz]

#print axioms digitalBasisMoment_bounds
#print axioms tendsto_log_digitalBasisMoment_div_log
#print axioms tendsto_digitalBasisMoment_div_atTop
#print axioms rep_count_identity
#print axioms sum_pow_sumRep_double_radixCantor
#print axioms pow_le_sum_pow_sumRep_digitalBasis_pow_four
