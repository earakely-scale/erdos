import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Erdős #588: the tangent parameters for the sharp three-point-line configuration

For `n > 0` put `θ_j = π/6 + (n + 1)π/(3n) + jπ/n` (`sylvesterAngle n j`) and `t_j = tan θ_j`
(`sylvesterParam n j`). Then `θ_j = π/2 + (3j + 1)π/(3n)`, and

* `cos θ_j ≠ 0` for every `j : ℕ` (`cos_sylvesterAngle_ne_zero`): it would need `3n ∣ 3j + 1`;
* `t` is injective on `j < n` (`sylvesterParam_injOn`): `tan θ_i = tan θ_j` gives
  `sin (θ_j - θ_i) = 0`, i.e. `n ∣ j - i`;
* `t_i t_j + t_i t_l + t_j t_l = 1 ↔ n ∣ i + j + l + 1` for all `i j l : ℕ`
  (`sylvesterParam_mul_add_eq_one_iff`): the left side says `cos (θ_i + θ_j + θ_l) = 0`, and
  `θ_i + θ_j + θ_l = 3π/2 + (i + j + l + 1)π/n`.

These are the parameters at which the collinearity criterion `ab + ac + bc = 1` on the acnodal
cubic `(1 + t², t(1 + t²))` becomes a divisibility condition: supporting lemmas for
`f₃(n) ≥ (n² - 3n)/6`, with no statement about `f₃` here.
-/

open Real

namespace ErdosSwarm.Erdos588

/-- For angles with nonzero cosines, the tangents satisfy `e₂ = 1` exactly when the cosine of the
sum of the angles vanishes: `cos (a + b + c) = cos a cos b cos c (1 - e₂)`. -/
theorem tan_mul_add_eq_one_iff {a b c : ℝ} (ha : cos a ≠ 0) (hb : cos b ≠ 0) (hc : cos c ≠ 0) :
    tan a * tan b + tan a * tan c + tan b * tan c = 1 ↔ cos (a + b + c) = 0 := by
  have key : 1 - (tan a * tan b + tan a * tan c + tan b * tan c) =
      cos (a + b + c) / (cos a * cos b * cos c) := by
    rw [cos_add, cos_add, sin_add, tan_eq_sin_div_cos, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
    field_simp
    ring
  rw [eq_comm, ← sub_eq_zero, key, div_eq_zero_iff]
  simp [ha, hb, hc]

/-- `sin (m π / n) = 0` exactly when `n ∣ m` (integers, `n ≠ 0`). -/
theorem sin_intCast_mul_pi_div_eq_zero_iff {n : ℤ} (hn : n ≠ 0) (m : ℤ) :
    sin (m * π / n) = 0 ↔ n ∣ m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h : (k : ℝ) * n = m := by
      rw [eq_div_iff hn'] at hk
      exact mul_right_cancel₀ pi_ne_zero (by linarith)
    have h' : k * n = m := by exact_mod_cast h
    exact ⟨k, by rw [← h']; ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; field_simp⟩

/-- The angle `θ_j = π/6 + (n + 1)π/(3n) + jπ/n`. -/
noncomputable def sylvesterAngle (n j : ℕ) : ℝ := π / 6 + (n + 1) * π / (3 * n) + j * π / n

/-- The parameter `t_j = tan θ_j` of the `j`-th point. -/
noncomputable def sylvesterParam (n j : ℕ) : ℝ := tan (sylvesterAngle n j)

/-- `θ_j = (3j + 1)π/(3n) + π/2`. -/
theorem sylvesterAngle_eq {n : ℕ} (hn : 0 < n) (j : ℕ) :
    sylvesterAngle n j = ((3 * j + 1 : ℕ) : ℤ) * π / ((3 * n : ℕ) : ℤ) + π / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold sylvesterAngle
  push_cast
  field_simp
  ring

theorem sylvesterAngle_sub {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    sylvesterAngle n j - sylvesterAngle n i = ((j : ℤ) - i : ℤ) * π / ((n : ℤ) : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold sylvesterAngle
  push_cast
  field_simp
  ring

/-- `θ_i + θ_j + θ_l = 3π/2 + (i + j + l + 1)π/n`. -/
theorem sylvesterAngle_add_add {n : ℕ} (hn : 0 < n) (i j l : ℕ) :
    sylvesterAngle n i + sylvesterAngle n j + sylvesterAngle n l =
      ((i + j + l + 1 : ℕ) : ℤ) * π / ((n : ℤ) : ℝ) + π / 2 + π := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold sylvesterAngle
  push_cast
  field_simp
  ring

/-- `cos θ_j ≠ 0` for every `j : ℕ`. -/
theorem cos_sylvesterAngle_ne_zero {n : ℕ} (hn : 0 < n) (j : ℕ) :
    cos (sylvesterAngle n j) ≠ 0 := by
  have h3n : ((3 * n : ℕ) : ℤ) ≠ 0 := by omega
  rw [sylvesterAngle_eq hn, cos_add_pi_div_two, neg_ne_zero, Ne,
    sin_intCast_mul_pi_div_eq_zero_iff h3n]
  intro h
  have h3 : (3 : ℤ) ∣ ((3 * j + 1 : ℕ) : ℤ) := Dvd.dvd.trans ⟨(n : ℤ), by push_cast; ring⟩ h
  omega

/-- The parameters `t_j`, `j < n`, are distinct. -/
theorem sylvesterParam_injOn {n : ℕ} (hn : 0 < n) : Set.InjOn (sylvesterParam n) (Set.Iio n) := by
  intro i hi j hj h
  rw [Set.mem_Iio] at hi hj
  have hci := cos_sylvesterAngle_ne_zero hn i
  have hcj := cos_sylvesterAngle_ne_zero hn j
  have hnz : (n : ℤ) ≠ 0 := by omega
  unfold sylvesterParam at h
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_eq_div_iff hci hcj] at h
  have h0 : sin (sylvesterAngle n j - sylvesterAngle n i) = 0 := by
    rw [sin_sub]
    linarith
  rw [sylvesterAngle_sub hn, sin_intCast_mul_pi_div_eq_zero_iff hnz] at h0
  have := Int.eq_zero_of_abs_lt_dvd h0 (by rw [abs_lt]; omega)
  omega

theorem sylvesterParam_eq_iff {n i j : ℕ} (hi : i < n) (hj : j < n) :
    sylvesterParam n i = sylvesterParam n j ↔ i = j :=
  ⟨fun h ↦ sylvesterParam_injOn (by omega) hi hj h, fun h ↦ by rw [h]⟩

/-- **The divisibility criterion.** For `n > 0` and all `i j l : ℕ`,
`t_i t_j + t_i t_l + t_j t_l = 1` exactly when `n ∣ i + j + l + 1`. -/
theorem sylvesterParam_mul_add_eq_one_iff {n : ℕ} (hn : 0 < n) (i j l : ℕ) :
    sylvesterParam n i * sylvesterParam n j + sylvesterParam n i * sylvesterParam n l +
      sylvesterParam n j * sylvesterParam n l = 1 ↔ n ∣ i + j + l + 1 := by
  have hnz : (n : ℤ) ≠ 0 := by omega
  unfold sylvesterParam
  rw [tan_mul_add_eq_one_iff (cos_sylvesterAngle_ne_zero hn i) (cos_sylvesterAngle_ne_zero hn j)
    (cos_sylvesterAngle_ne_zero hn l), sylvesterAngle_add_add hn, cos_add_pi, cos_add_pi_div_two,
    neg_neg, sin_intCast_mul_pi_div_eq_zero_iff hnz, Int.natCast_dvd_natCast]

end ErdosSwarm.Erdos588
