import ErdosSwarm

/-! The Stirling expansion, the nonintegrality theorem, and its first values. -/

open ErdosSwarm.Erdos252
open scoped ArithmeticFunction.sigma

example (x k : ℕ) : x ^ k = ∑ i ∈ Finset.range (k + 1),
    Nat.stirlingSecond k i * x.descFactorial i :=
  pow_eq_sum_stirlingSecond_mul_descFactorial x k

example {k : ℕ} (hk : 2 ≤ k) (z : ℤ) :
    (∑ j ∈ Finset.Icc 1 k, (σ k j : ℚ) * (Nat.stirlingSecond k j : ℚ) / (j : ℚ) ^ k) ≠
      (z : ℚ) :=
  sigmaStirlingConstant_ne_int hk z

example : sigmaStirlingConstant 1 = 1 := by decide +kernel
example : sigmaStirlingConstant 2 = 9 / 4 := by decide +kernel
example : sigmaStirlingConstant 3 = 1169 / 216 := by decide +kernel
example : sigmaStirlingConstant 4 = 107675 / 6912 := by decide +kernel

#print axioms ErdosSwarm.Erdos252.pow_eq_sum_stirlingSecond_mul_descFactorial
#print axioms ErdosSwarm.Erdos252.sigmaStirlingConstant_ne_int
