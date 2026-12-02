import ErdosSwarm.Erdos30SingerIntervals

/-!
# Erdős #30: a prime-power interval of ratio `r` gives the lower coefficient `√r`

For one fixed `r > 0`, assume that every sufficiently large real `x` has a prime
power `q` with `r * x ≤ q ≤ x`.

Under it, the finite Singer alternative `q + 1 ≤ h N ∨ N ≤ q * h N`, applied at
`x = √N / √r`, gives `√r * √N ≤ h N` for all large `N`, with no additive error, and hence
`√r ≤ liminf h(N) / √N`. If the interval hypothesis holds for every `0 < r < R`
with `R > 0`, taking the limit from the left gives the lower bound `√R`.
-/

namespace ErdosSwarm.Erdos30

open Filter

local notation "h" => _root_.Erdos30.h

/-- **Conditional.** Assume that for one fixed `r > 0` every sufficiently large real `x`
has a prime power in `[r * x, x]` (an assumption, not proved here). Then
`√r * √N ≤ h N` for all sufficiently large `N`. -/
theorem eventually_sqrt_mul_sqrt_le_h_of_primePow_intervals (r : ℝ) (hr : 0 < r)
    (hpp : ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, IsPrimePow q ∧ r * x ≤ (q : ℝ) ∧ (q : ℝ) ≤ x) :
    ∀ᶠ N : ℕ in atTop, Real.sqrt r * Real.sqrt N ≤ (h N : ℝ) := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hx : Tendsto (fun N : ℕ => Real.sqrt N / Real.sqrt r) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hsr
  filter_upwards [hx.eventually hpp] with N ⟨q, hq, hlo, hhi⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  -- The lower end of the interval: `r * (√N / √r) = √r * √N`.
  have hlo' : Real.sqrt r * Real.sqrt N ≤ q := by
    calc Real.sqrt r * Real.sqrt N = r * (Real.sqrt N / Real.sqrt r) := by
          rw [mul_div_assoc', eq_div_iff hsr.ne', mul_right_comm, Real.mul_self_sqrt hr.le]
      _ ≤ q := hlo
  rcases succ_le_h_or_le_mul_h_of_isPrimePow q N hq with hcase | hcase
  · -- `q + 1 ≤ h N`: use `q ≥ r * x`.
    have hcase' : (q : ℝ) + 1 ≤ h N := by exact_mod_cast hcase
    linarith only [hlo', hcase']
  · -- `N ≤ q * h N`: use `q ≤ x`, that is `q * √r ≤ √N`.
    have hcase' : (N : ℝ) ≤ q * h N := by exact_mod_cast hcase
    have hhi' : (q : ℝ) * Real.sqrt r ≤ Real.sqrt N := (le_div_iff₀ hsr).mp hhi
    refine le_of_mul_le_mul_left ?_ hq0
    calc (q : ℝ) * (Real.sqrt r * Real.sqrt N) = (q * Real.sqrt r) * Real.sqrt N := by ring
      _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_right hhi' (Real.sqrt_nonneg _)
      _ = N := Real.mul_self_sqrt N.cast_nonneg
      _ ≤ q * h N := hcase'

/-- **Conditional.** Under the same assumed prime-power interval of ratio `r`,
`√r ≤ liminf h(N) / √N`. The liminf is a genuine real liminf because `h N ≤ 2 √N`. -/
theorem sqrt_le_liminf_h_div_sqrt_of_primePow_intervals (r : ℝ) (hr : 0 < r)
    (hpp : ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, IsPrimePow q ∧ r * x ≤ (q : ℝ) ∧ (q : ℝ) ≤ x) :
    Real.sqrt r ≤ liminf (fun N : ℕ => (h N : ℝ) / Real.sqrt N) atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => (h N : ℝ) / Real.sqrt N) :=
    isBoundedUnder_of_eventually_le (a := 2) (.of_forall fun N =>
      div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by norm_num) (h_le_two_sqrt N))
  refine le_liminf_of_le hbdd.isCoboundedUnder_ge ?_
  filter_upwards [eventually_sqrt_mul_sqrt_le_h_of_primePow_intervals r hr hpp,
    eventually_gt_atTop 0] with N hN hpos
  exact (le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos))).mpr hN

/-- If prime powers eventually occur in `[r * x, x]` for each `0 < r < R`, then
`√R ≤ liminf h(N) / √N`. The threshold for `x` may depend on `r`. -/
theorem sqrt_le_liminf_h_div_sqrt_of_primePow_intervals_lt {R : ℝ} (hR : 0 < R)
    (hpp : ∀ r : ℝ, 0 < r → r < R →
      ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, IsPrimePow q ∧ r * x ≤ (q : ℝ) ∧ (q : ℝ) ≤ x) :
    Real.sqrt R ≤ liminf (fun N : ℕ => (h N : ℝ) / Real.sqrt N) atTop := by
  apply le_of_tendsto (Real.continuous_sqrt.continuousWithinAt (s := Set.Iio R) (x := R))
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  exact sqrt_le_liminf_h_div_sqrt_of_primePow_intervals r hr.1 (hpp r hr.1 hr.2)

end ErdosSwarm.Erdos30
