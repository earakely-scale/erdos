import Mathlib

/-!
# Erdős #530: the common-spacing obstruction for full rows

This is the end of "The full-row spacing attempt" in `experiments/erdos530/lower-method/NOTES.md`:
formulas (3) and (4) and the table of tests `u(h)`. Centring the common spacing at `h ≥ 1/2` and
choosing the load `ρ` freely cannot beat the accepted full-row constant
`C_row = √(1331/7776)`.

* `spacingTestBound h` is `u(h)`, the bound on the triple-hit probability `τ` from the tests
  `j = 2` on `[1/2, 1]`, `j = 3` on `[1, 3/2]` and `j → ∞` on `[3/2, ∞)`.
* `spacingCertificate h ρ τ` is `B(h, ρ, τ)` of (3):
  `(ρ/2 − ρ²/8 + (τ/3)·[h²ρ² − hρ]₊)/√ρ`.
* `spacingTestBound_le_sq`: `u(h) ≤ p² = 1/(2h)²`, so `D₀ = 1/8 − h²u/3 ≥ 1/24`
  (`one_div_twentyFour_le`).
* `certificate_four`: formula (4), `1152·A³ ≤ 1331·D₀` with `A = 1/2 − hu/3`, for every
  `h ≥ 1/2`. On each interval, `1331·D₀ − 1152·A³` is `(h − 1)·Q(h)` over a positive
  denominator, and the quintic `Q` has positive Bernstein coefficients on `[1/2, 1]` and `[1, 3/2]`
  and positive Taylor coefficients at `3/2`.
* `spacingCertificate_le`: for `h ≥ 1/2`, `ρ > 0` and `τ ≤ u(h)`, `B(h, ρ, τ) ≤ √(1331/7776)`.
  On the zero-surplus branch the bound is `(1/2 − ρ/8)√ρ ≤ 2/(3√3) < C_row`; on the positive branch
  `27·D₀·ρ(A − D₀ρ)² ≤ 4A³`, because `4A³ − 27x(A − x)² = (A − 3x)²(4A − 3x)`, and (4) finishes.
* `spacingCertificate_one`: equality at `h = 1`, `ρ = 11/6`, `τ = 1/8`, so the bound is sharp and
  the common-spacing optimization in (3) is exhausted.
-/

namespace ErdosSwarm.Erdos530SpacingObstruction

/-- The test bound `u(h)` of the table in `experiments/erdos530/lower-method/NOTES.md`:
`T₂(1/(2h))` on `[1/2, 1]`, `T₃(1/(2h))` on `[1, 3/2]` and `p³ = 1/(8h³)` beyond. -/
noncomputable def spacingTestBound (h : ℝ) : ℝ :=
  if h ≤ 1 then (4 * h ^ 2 - 8 * h + 5) / (8 * h ^ 2)
  else if h ≤ 3 / 2 then (4 * h ^ 2 - 12 * h + 11) / (24 * h ^ 2)
  else 1 / (8 * h ^ 3)

/-- The limiting certificate `B(h, ρ, τ)` of formula (3). -/
noncomputable def spacingCertificate (h ρ τ : ℝ) : ℝ :=
  (ρ / 2 - ρ ^ 2 / 8 + τ / 3 * max (h ^ 2 * ρ ^ 2 - h * ρ) 0) / Real.sqrt ρ

/-- Each test obeys the uniform law of two phases: `u(h) ≤ p² = 1/(2h)²`. -/
theorem spacingTestBound_le_sq {h : ℝ} (hh : 1 / 2 ≤ h) :
    spacingTestBound h ≤ 1 / (2 * h) ^ 2 := by
  have h0 : 0 < h := by linarith
  unfold spacingTestBound
  split_ifs with h1 h2
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * h - 1) (by linarith : (0 : ℝ) ≤ 3 - 2 * h),
      sq_nonneg h]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * h - 1) (by linarith : (0 : ℝ) ≤ 5 - 2 * h),
      sq_nonneg h]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos h0 2, pow_pos h0 3]

/-- `u(h) ≥ 0`. -/
theorem spacingTestBound_nonneg {h : ℝ} (hh : 1 / 2 ≤ h) : 0 ≤ spacingTestBound h := by
  have h0 : 0 < h := by linarith
  unfold spacingTestBound
  split_ifs with h1 h2
  · apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg (h - 1)]
  · apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg (2 * h - 3)]
  · positivity

/-- `D₀ = 1/8 − h²u/3 ≥ 1/24`. -/
theorem one_div_twentyFour_le {h : ℝ} (hh : 1 / 2 ≤ h) :
    1 / 24 ≤ 1 / 8 - h ^ 2 * spacingTestBound h / 3 := by
  have h0 : 0 < h := by linarith
  have hu := spacingTestBound_le_sq hh
  have : h ^ 2 * spacingTestBound h ≤ h ^ 2 * (1 / (2 * h) ^ 2) :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  have e : h ^ 2 * (1 / (2 * h) ^ 2) = 1 / 4 := by field_simp; ring
  linarith

/-- Formula (4): `1152·A³ ≤ 1331·D₀` with `A = 1/2 − hu/3` and `D₀ = 1/8 − h²u/3`, for every
`h ≥ 1/2`. Equality holds only at `h = 1`. -/
theorem certificate_four {h : ℝ} (hh : 1 / 2 ≤ h) :
    1152 * (1 / 2 - h * spacingTestBound h / 3) ^ 3 ≤
      1331 * (1 / 8 - h ^ 2 * spacingTestBound h / 3) := by
  have h0 : 0 < h := by linarith
  unfold spacingTestBound
  split_ifs with h1 h2
  · -- `j = 2` on `[1/2, 1]`
    have ha : 0 ≤ h - 1 / 2 := by linarith
    have hb : 0 ≤ 1 - h := by linarith
    have hQ : 0 ≤ -(64 * h ^ 5 - 3558 * h ^ 4 + 6806 * h ^ 3 - 4925 * h ^ 2 + 1375 * h - 125) := by
      nlinarith [pow_nonneg hb 5, mul_nonneg ha (pow_nonneg hb 4),
        mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 3), mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 2),
        mul_nonneg (pow_nonneg ha 4) hb, pow_nonneg ha 5]
    have e : 1331 * (1 / 8 - h ^ 2 * ((4 * h ^ 2 - 8 * h + 5) / (8 * h ^ 2)) / 3) -
        1152 * (1 / 2 - h * ((4 * h ^ 2 - 8 * h + 5) / (8 * h ^ 2)) / 3) ^ 3 =
        (1 - h) * -(64 * h ^ 5 - 3558 * h ^ 4 + 6806 * h ^ 3 - 4925 * h ^ 2 + 1375 * h - 125) /
          (12 * h ^ 3) := by
      field_simp; ring
    have := div_nonneg (mul_nonneg hb hQ) (by positivity : (0 : ℝ) ≤ 12 * h ^ 3)
    linarith
  · -- `j = 3` on `[1, 3/2]`
    have ha : 0 ≤ h - 1 := by linarith
    have hb : 0 ≤ 3 / 2 - h := by linarith
    have hQ : 0 ≤ 64 * h ^ 5 - 26198 * h ^ 4 + 73852 * h ^ 3 - 61391 * h ^ 2 + 16093 * h - 1331 := by
      nlinarith [pow_nonneg hb 5, mul_nonneg ha (pow_nonneg hb 4),
        mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 3), mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 2),
        mul_nonneg (pow_nonneg ha 4) hb, pow_nonneg ha 5]
    have e : 1331 * (1 / 8 - h ^ 2 * ((4 * h ^ 2 - 12 * h + 11) / (24 * h ^ 2)) / 3) -
        1152 * (1 / 2 - h * ((4 * h ^ 2 - 12 * h + 11) / (24 * h ^ 2)) / 3) ^ 3 =
        (h - 1) * (64 * h ^ 5 - 26198 * h ^ 4 + 73852 * h ^ 3 - 61391 * h ^ 2 + 16093 * h - 1331) /
          (324 * h ^ 3) := by
      field_simp; ring
    have := div_nonneg (mul_nonneg ha hQ) (by positivity : (0 : ℝ) ≤ 324 * h ^ 3)
    linarith
  · -- `j → ∞` on `[3/2, ∞)`
    have ht : 0 ≤ h - 3 / 2 := by linarith
    have ha : 0 ≤ h - 1 := by linarith
    have hQ : 0 ≤ 537 * h ^ 5 - 794 * h ^ 4 + 70 * h ^ 3 + 70 * h ^ 2 - 2 * h - 2 := by
      nlinarith [ht, pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5]
    have e : 1331 * (1 / 8 - h ^ 2 * (1 / (8 * h ^ 3)) / 3) -
        1152 * (1 / 2 - h * (1 / (8 * h ^ 3)) / 3) ^ 3 =
        (h - 1) * (537 * h ^ 5 - 794 * h ^ 4 + 70 * h ^ 3 + 70 * h ^ 2 - 2 * h - 2) /
          (24 * h ^ 6) := by
      field_simp; ring
    have := div_nonneg (mul_nonneg ha hQ) (by positivity : (0 : ℝ) ≤ 24 * h ^ 6)
    linarith

/-- `y² ≤ c` gives `y ≤ √c`. -/
private theorem le_sqrt_of_sq_le {y c : ℝ} (hy : y ^ 2 ≤ c) : y ≤ Real.sqrt c :=
  (le_abs_self y).trans (Real.abs_le_sqrt hy)

/-- The optimisation over the load: if `D > 0` and `1152·A³ ≤ 1331·D`, then
`(A − Dρ)·√ρ ≤ √(1331/7776)` for every `ρ ≥ 0`. -/
theorem load_le_of_certificate {A D s : ℝ} (hD : 0 < D) (hcert : 1152 * A ^ 3 ≤ 1331 * D)
    (hs : 0 ≤ s) : (A - D * s ^ 2) * s ≤ Real.sqrt (1331 / 7776) := by
  rcases le_or_gt (A - D * s ^ 2) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg hs).trans (Real.sqrt_nonneg _)
  · apply le_sqrt_of_sq_le
    have hx : 0 ≤ D * s ^ 2 := by positivity
    have hA : 0 < A := by linarith
    -- `4A³ − 27x(A − x)² = (A − 3x)²(4A − 3x)` with `x = D s²`
    have amgm : 27 * (D * s ^ 2) * (A - D * s ^ 2) ^ 2 ≤ 4 * A ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (A - 3 * (D * s ^ 2))) (by linarith : (0 : ℝ) ≤ 4 * A - 3 * (D * s ^ 2))]
    have key : D * (7776 * (s ^ 2 * (A - D * s ^ 2) ^ 2)) ≤ D * 1331 := by nlinarith
    have := le_of_mul_le_mul_left key hD
    nlinarith

/-- The zero-surplus branch: `(1/2 − s²/8)·s ≤ √(1331/7776)` (its maximum is `2/(3√3)`). -/
theorem zero_branch_le {s : ℝ} (hs : 0 ≤ s) : (1 / 2 - s ^ 2 / 8) * s ≤ Real.sqrt (1331 / 7776) := by
  rcases le_or_gt (1 / 2 - s ^ 2 / 8) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg hs).trans (Real.sqrt_nonneg _)
  · apply le_sqrt_of_sq_le
    -- `4/27 − s²(1/2 − s²/8)² = (3s² − 4)²(16 − 3s²)/1728`
    have h16 : 0 ≤ 16 - 3 * s ^ 2 := by linarith
    nlinarith [mul_nonneg (sq_nonneg (3 * s ^ 2 - 4)) h16]

/-- **The common-spacing obstruction.** For a centre `h ≥ 1/2` of the spacing, any load `ρ > 0`
and any uniform triple-hit bound `τ ≤ u(h)`, the certificate (3) is at most
`C_row = √(1331/7776)`. -/
theorem spacingCertificate_le {h ρ τ : ℝ} (hh : 1 / 2 ≤ h) (hρ : 0 < ρ)
    (hτ : τ ≤ spacingTestBound h) : spacingCertificate h ρ τ ≤ Real.sqrt (1331 / 7776) := by
  set u := spacingTestBound h with hu_def
  have hu0 : 0 ≤ u := spacingTestBound_nonneg hh
  have hD : 1 / 24 ≤ 1 / 8 - h ^ 2 * u / 3 := one_div_twentyFour_le hh
  have hcert : 1152 * (1 / 2 - h * u / 3) ^ 3 ≤ 1331 * (1 / 8 - h ^ 2 * u / 3) := certificate_four hh
  set s := Real.sqrt ρ with hs_def
  have hs0 : 0 < s := Real.sqrt_pos.2 hρ
  have hρs : ρ = s ^ 2 := (Real.sq_sqrt hρ.le).symm
  unfold spacingCertificate
  rw [← hs_def, div_le_iff₀ hs0]
  rcases le_total (h ^ 2 * ρ ^ 2 - h * ρ) 0 with hx | hx
  · rw [max_eq_right hx]
    have := mul_le_mul_of_nonneg_left (zero_branch_le hs0.le) hs0.le
    rw [hρs]
    nlinarith
  · rw [max_eq_left hx]
    have hτu : τ / 3 * (h ^ 2 * ρ ^ 2 - h * ρ) ≤ u / 3 * (h ^ 2 * ρ ^ 2 - h * ρ) :=
      mul_le_mul_of_nonneg_right (by linarith) hx
    have hl := load_le_of_certificate (by linarith) hcert hs0.le
    have := mul_le_mul_of_nonneg_left hl hs0.le
    rw [hρs] at hτu ⊢
    nlinarith

/-- The bound is attained at `h = 1`, `ρ = 11/6`, `τ = u(1) = 1/8`. -/
theorem spacingCertificate_one :
    spacingCertificate 1 (11 / 6) (1 / 8) = Real.sqrt (1331 / 7776) := by
  unfold spacingCertificate
  have hs : Real.sqrt (11 / 6) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [show (1331 / 7776 : ℝ) = (11 / 36) ^ 2 * (11 / 6) by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num), div_eq_iff hs, max_eq_left (by norm_num)]
  rw [mul_assoc, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `u(1) = 1/8`. -/
theorem spacingTestBound_one : spacingTestBound 1 = 1 / 8 := by
  unfold spacingTestBound; norm_num

end ErdosSwarm.Erdos530SpacingObstruction
