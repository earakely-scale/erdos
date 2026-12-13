import Mathlib

/-!
# Erdős #530: the layered two-moment occupation bound and its ceiling

This is formula (2) of `experiments/erdos530/lower-method/NOTES.md` ("What the two moments can
certify"), the all-`k` form of the `k = 1` step in `ErdosSwarm/Erdos530Bonferroni.lean`.

* `two_mul_le_layer`: for an integer `r ≥ 1` and any `k`, `2kr ≤ k(k+1) + r(r−1)`, because the
  gap is `(r−k)(r−k−1) ≥ 0` (a product of consecutive integers).
* `layer_expect_le`: weighting this over a finite law, the two moments `E R` and `E R(R−1)` give
  `E[2kR − R(R−1)] ≤ k(k+1)·Pr(R > 0)`, i.e. `Pr(R > 0) ≥ μ(2k − v)/(k(k+1))` for
  `E R = μ`, `E R(R−1) = μv`.
* `layer_coeff_sq_le`: the squared coefficient of each layer is at most `8/27`, from
  `32k³ − 27μ(2k−μ)² = (2k−3μ)²(8k−3μ)` and `(k+1)² ≥ 4k`. With `δ = 1/2` this is the
  ceiling `√((1/2)·(8/27)) = 2/(3√3) = c₀`: two moments alone cannot beat `c₀`.
-/

namespace ErdosSwarm.Erdos530MomentLayers

open Finset

/-- For `r ≥ 1`, `2kr ≤ k(k+1) + r(r−1)`: the gap is `(r−k)(r−k−1) ≥ 0`. -/
theorem two_mul_le_layer (k r : ℕ) (hr : 0 < r) : 2 * k * r ≤ k * (k + 1) + r * (r - 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hr
  have hs : 0 + s + 1 - 1 = s := by omega
  rw [hs]
  zify
  rcases le_or_gt k s with h | h
  · have h' : (0 : ℤ) ≤ (s : ℤ) - k := by omega
    nlinarith [mul_nonneg h' (by linarith : (0 : ℤ) ≤ (s : ℤ) - k + 1)]
  · have h' : (0 : ℤ) ≤ (k : ℤ) - s - 1 := by omega
    nlinarith [mul_nonneg h' (by linarith : (0 : ℤ) ≤ (k : ℤ) - s)]

/-- The pointwise bound in `ℝ`: `2kr − r(r−1) ≤ k(k+1)` for an integer `r ≥ 1`. -/
private theorem layer_point_le (k r : ℕ) (hr : 0 < r) :
    2 * k * (r : ℝ) - (r : ℝ) * ((r : ℝ) - 1) ≤ (k * (k + 1) : ℝ) := by
  have h := two_mul_le_layer k r hr
  have hc : ((2 * k * r : ℕ) : ℝ) ≤ ((k * (k + 1) + r * (r - 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hr.ne')] at hc
  linarith

/-- The weighted (expectation) form: `E[2kR − R(R−1)] ≤ k(k+1)·Pr(R > 0)` for nonnegative
weights `w` on a finite set `W`. -/
theorem layer_expect_le {Ω : Type*} (W : Finset Ω) (w : Ω → ℝ) (hw : ∀ ω ∈ W, 0 ≤ w ω)
    (R : Ω → ℕ) (k : ℕ) :
    ∑ ω ∈ W, w ω * (2 * k * (R ω : ℝ) - (R ω : ℝ) * ((R ω : ℝ) - 1)) ≤
      (k * (k + 1) : ℝ) * ∑ ω ∈ W.filter (fun ω => 0 < R ω), w ω := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω hω => ?_
  rcases Nat.eq_zero_or_pos (R ω) with h0 | hpos
  · simp [h0]
  · rw [if_pos hpos, mul_comm (k * (k + 1) : ℝ)]
    exact mul_le_mul_of_nonneg_left (layer_point_le k (R ω) hpos) (hw ω hω)

/-- Each layer's squared coefficient is at most `8/27`: for `1 ≤ k` and `0 ≤ μ ≤ k`,
`μ(2k − μ)²/(k(k+1))² ≤ 8/27`. -/
theorem layer_coeff_sq_le {k μ : ℝ} (hk : 1 ≤ k) (hμ0 : 0 ≤ μ) (hμk : μ ≤ k) :
    μ * (2 * k - μ) ^ 2 / (k * (k + 1)) ^ 2 ≤ 8 / 27 := by
  have hk0 : 0 < k := by linarith
  have hcubic : 32 * k ^ 3 - 27 * (μ * (2 * k - μ) ^ 2) = (2 * k - 3 * μ) ^ 2 * (8 * k - 3 * μ) := by
    ring
  have h1 : 27 * (μ * (2 * k - μ) ^ 2) ≤ 32 * k ^ 3 := by
    have : 0 ≤ (2 * k - 3 * μ) ^ 2 * (8 * k - 3 * μ) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have h2 : 4 * k ≤ (k + 1) ^ 2 := by nlinarith [sq_nonneg (k - 1)]
  have h3 : 32 * k ^ 3 ≤ 8 * (k * (k + 1)) ^ 2 := by
    have hk2 : 0 ≤ 8 * k ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hk2]
  have hden : 0 < (k * (k + 1)) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  -- `0 ≤ μ` is not needed: for `μ < 0` the left side is `≤ 0`, and the identity covers it.
  have _ := hμ0
  linarith

end ErdosSwarm.Erdos530MomentLayers
