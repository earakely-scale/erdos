import ErdosSwarm

/-! Checks for the sharp measure and upper frequency of normalized prime gaps strictly between
zero and one: the constant `b = 1 / (K + 1 + √((K + 1)² - 2))`, the lower bound `1/2 ≤ K` for
sieve constants, the quadratic constraint, the value `b = (2 - √2)/2 > 1/4` at `K = 1`, and the
strict improvement over `1 / (2 (K + 1))`. -/

open ErdosSwarm.Erdos5 Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace CheckSharpSmallGapMass

example {K : ℝ≥0} (hK : SieveBound K) {θ : ℝ}
    (hθ : θ < 1 / ((K : ℝ) + 1 + Real.sqrt (((K : ℝ) + 1) ^ 2 - 2))) :
    ∃ᶠ N : ℕ in atTop, θ < (empiricalGapLaw N : Measure ℝ).real (Ioo 0 1) :=
  frequently_lt_empiricalGapLaw_Ioo_zero_one_sharp hK hθ

example {K : ℝ≥0} (hK : SieveBound K) :
    ENNReal.ofReal (1 / ((K : ℝ) + 1 + Real.sqrt (((K : ℝ) + 1) ^ 2 - 2)) / K) ≤
      volume (_root_.Erdos5.limitPointSet ∩ Ioo 0 1) :=
  le_volume_limitPointSet_inter_Ioo_zero_one_sharp hK

-- Every sieve constant is at least one half.
example {K : ℝ≥0} (hK : SieveBound K) : 1 / 2 ≤ (K : ℝ) :=
  half_le_of_sieveBound hK

-- The quadratic constraint for a law with truncated first moment at most `1`.
example {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : ℝ≥0} (hν : ν ≤ K • (volume : Measure ℝ))
    (hK : 0 < (K : ℝ)) (h0 : ν (Iio 0) = 0)
    (hM : ∫⁻ x, ENNReal.ofReal (min x (1 + 1 / (K : ℝ))) ∂ν ≤ 1) :
    ν.real (Iio 1) ^ 2 + (1 - ν.real (Iio 1)) ^ 2 ≤ 2 * K * ν.real (Iio 1) := by
  have h := sq_add_sq_le_of_lintegral_min_le (M := 1) hν hK h0 (by simpa using hM)
  simpa using h

-- At `K = 1` the sharp constant is `(2 - √2)/2`, which exceeds the old constant `1/4`.
example : 1 / (((1 : ℝ≥0) : ℝ) + 1 + Real.sqrt ((((1 : ℝ≥0) : ℝ) + 1) ^ 2 - 2)) =
    (2 - Real.sqrt 2) / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 2 + Real.sqrt 2 := by positivity
  rw [NNReal.coe_one, show ((1 : ℝ) + 1) ^ 2 - 2 = 2 by norm_num,
    show (1 : ℝ) + 1 = 2 by norm_num, div_eq_div_iff hpos.ne' two_ne_zero]
  nlinarith

example : 1 / (2 * (((1 : ℝ≥0) : ℝ) + 1)) = 1 / 4 := by norm_num

example : (1 : ℝ) / 4 < (2 - Real.sqrt 2) / 2 := by
  have h : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

-- The sharp constant strictly improves `1 / (2 (K + 1))` for every sieve constant.
example {K : ℝ≥0} (_hK : SieveBound K) :
    1 / (2 * ((K : ℝ) + 1)) < 1 / ((K : ℝ) + 1 + Real.sqrt (((K : ℝ) + 1) ^ 2 - 2)) :=
  inv_two_mul_lt_sharp K

-- At `K = 1` the frequency bound holds for every threshold below `(2 - √2)/2`.
example (hK : SieveBound 1) {θ : ℝ} (hθ : θ < (2 - Real.sqrt 2) / 2) :
    ∃ᶠ N : ℕ in atTop, θ < (empiricalGapLaw N : Measure ℝ).real (Ioo 0 1) := by
  apply frequently_lt_empiricalGapLaw_Ioo_zero_one_sharp hK
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 2 + Real.sqrt 2 := by positivity
  rw [NNReal.coe_one, show ((1 : ℝ) + 1) ^ 2 - 2 = 2 by norm_num,
    show (1 : ℝ) + 1 = 2 by norm_num,
    show (1 : ℝ) / (2 + Real.sqrt 2) = (2 - Real.sqrt 2) / 2 by
      rw [div_eq_div_iff hpos.ne' two_ne_zero]; nlinarith]
  exact hθ

#print axioms frequently_lt_empiricalGapLaw_Ioo_zero_one_sharp
#print axioms le_volume_limitPointSet_inter_Ioo_zero_one_sharp
#print axioms half_le_of_sieveBound
#print axioms sq_add_sq_le_of_lintegral_min_le
#print axioms inv_two_mul_lt_sharp

end CheckSharpSmallGapMass
