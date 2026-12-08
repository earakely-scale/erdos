import ErdosSwarm

/-! Root-import checks for the prime-pair weight and its shifted interval bound. -/

open Finset ErdosSwarm.Erdos5

namespace CheckPrimePairWeight

example (h : ℕ) : primePairWeight h =
    ∏ p ∈ h.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / (p - 2) := rfl

example {h : ℕ} (hh : 0 < h) :
    primePairWeight h ≤ 3 * ∑ d ∈ h.divisors, 1 / (d : ℝ) := by
  simpa only [one_div] using primePairWeight_le_three_mul_sum_divisors hh

example (H L : ℕ) :
    ∑ h ∈ Ioc H (H + L), primePairWeight h ≤ 6 * L + 3 * (1 + Real.log (H + L)) :=
  sum_primePairWeight_Ioc_le H L

example : primePairWeight 1 = 1 := by simp [primePairWeight]

example : primePairWeight 0 = 1 := by simp [primePairWeight]

example : primePairWeight 30 = 8 / 3 := by
  have hp : (30 : ℕ).primeFactors.filter (2 < ·) = {3, 5} := by decide +kernel
  rw [primePairWeight, hp]
  norm_num

example (H : ℕ) : ∑ h ∈ Ioc H (H + 0), primePairWeight h = 0 := by simp

example : ∑ h ∈ Ioc 4 8, primePairWeight h = 83 / 15 := by
  have hi : Ioc 4 8 = ({5, 6, 7, 8} : Finset ℕ) := by decide +kernel
  have h5 : (5 : ℕ).primeFactors.filter (2 < ·) = {5} := by decide +kernel
  have h6 : (6 : ℕ).primeFactors.filter (2 < ·) = {3} := by decide +kernel
  have h7 : (7 : ℕ).primeFactors.filter (2 < ·) = {7} := by decide +kernel
  have h8 : (8 : ℕ).primeFactors.filter (2 < ·) = ∅ := by decide +kernel
  simp (disch := decide) only [hi, sum_insert, sum_singleton]
  unfold primePairWeight
  rw [h5, h6, h7, h8]
  norm_num

#print axioms ErdosSwarm.Erdos5.primePairWeight_le_three_mul_sum_divisors
#print axioms ErdosSwarm.Erdos5.sum_reciprocal_divisors_Ioc_le
#print axioms ErdosSwarm.Erdos5.sum_primePairWeight_Ioc_le

end CheckPrimePairWeight
