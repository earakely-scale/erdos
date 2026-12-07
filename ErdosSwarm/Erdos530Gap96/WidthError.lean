import ErdosSwarm.Erdos530Gap96.Energy

/-!
# The finite width error for the 24/25 bound in Erdős #530

Equation (12) of `experiments/erdos530/upper-deletion-sharper/NOTES.md`, §5, is the
error in the terminal width estimate. At the fixed refinement level `L = 2^46`, write
`m = 2^512 x^8`. The error is a polynomial with nonnegative coefficients in `R` and
`1/x`, so its maximum occurs at `R = 1000` and `x = 1`. There the error is
approximately `0.000373553485`. The Sidon containers refined in the construction come
from [Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap96

noncomputable section

set_option exponentiation.threshold 1024

/-- Equation (12) in the variables `R` and `u = (m/2^512)^(-1/8)`. -/
private def normalizedError (R u : ℝ) : ℝ :=
  25 / 8 * (3136 / 2 ^ 25 * u ^ 2 +
    14 * R * (u ^ 8 / 2 ^ 466 + 300 * u ^ 4 / 2 ^ 135 + 8 * u / 2 ^ 32) +
    R ^ 2 * (48 * u ^ 4 / 2 ^ 217 + 401 * (108 * 2 ^ 138 + 1) * u ^ 8 / 2 ^ 512))

private theorem normalizedError_lt {R u : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1000)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) : normalizedError R u < 4 / 10000 := by
  calc
    normalizedError R u ≤ normalizedError 1000 1 := by
      unfold normalizedError
      gcongr
    _ < 374 / 10 ^ 6 := by norm_num [normalizedError]
    _ < _ := by norm_num

/-- The error (12) and the packing side conditions at the finite parameters of the
24/25 plan (W6). -/
theorem width_error_96 {m R : ℝ} (hm : (2 : ℝ) ^ 512 ≤ m) (hR0 : 25 / 2 ≤ R) (hR1 : R ≤ 1000) :
    W96 0 * (3136 * m * multBound m / packScale m ^ 2 +
        14 * R * level96 / m * (1 + 300 * multBound m + 8 * packScale m) +
        R ^ 2 / m ^ 2 * (48 * progBound m + 100 * quadBound m + 2 * repBound m + width * m)) <
      4 / 10000 ∧
    2 * (14 * m) * multBound m ≤ packScale m ^ 2 ∧ 1 ≤ packScale m := by
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hr : 1 ≤ m / 2 ^ 512 := (one_le_div (by positivity)).2 hm
  set x : ℝ := (m / 2 ^ 512) ^ (1 / 8 : ℝ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hr (by norm_num)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hx8 : x ^ 8 = m / 2 ^ 512 := by
    rw [hx, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hscale : m = 2 ^ 512 * x ^ 8 := by rw [hx8]; ring
  have hsqrt : Real.sqrt m = 2 ^ 256 * x ^ 4 := by
    rw [hscale, show (2 : ℝ) ^ 512 * x ^ 8 = (2 ^ 256 * x ^ 4) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hL : (level96 : ℝ) = 2 ^ 46 := by norm_num [level96]
  have hLroot : (level96 : ℝ) ^ (1 / 2 : ℝ) = 2 ^ 23 := by
    rw [hL, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have hthree (a : ℝ) (ha : 0 ≤ a) : a ^ (3 / 2 : ℝ) = (a ^ (1 / 2 : ℝ)) ^ 3 := by
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  have hJ : multBound m = 2 ^ 331 * x ^ 4 := by
    rw [multBound, hsqrt, hthree _ (by positivity), hLroot]
    ring
  have hP : progBound m = 2 ^ 807 * x ^ 12 := by
    rw [progBound, hthree _ hm0.le, ← Real.sqrt_eq_rpow, hsqrt, hLroot]
    ring
  have hH : packScale m = 2 ^ 434 * x ^ 7 := by
    rw [packScale, hx, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [hJ, hP, hH]
  refine ⟨?_, ?_, ?_⟩
  · apply lt_of_eq_of_lt _ (normalizedError_lt (by linarith only [hR0]) hR1
      (inv_nonneg.mpr hx0.le) (inv_le_one_of_one_le₀ hx1))
    rw [W96_zero, quadBound, repBound, hL, width, hscale]
    unfold normalizedError
    field_simp [hx0.ne']
    ring
  · rw [hscale]
    calc
      _ = (28 * 2 ^ 843 : ℝ) * x ^ 12 := by ring
      _ ≤ 2 ^ 868 * x ^ 14 := by gcongr <;> norm_num
      _ = _ := by ring
  · exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hx1)

end

end ErdosSwarm.Erdos530Gap96
