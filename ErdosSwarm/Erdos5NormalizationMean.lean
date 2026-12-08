import ErdosSwarm.Erdos5Normalization
import ErdosSwarm.Erdos5Mean
import ErdosSwarm.Erdos5GapDensity

/-!
# Mean error in changing the prime-gap normalization

Write `pₙ` for the prime of index `n`. Changing the denominator of a prime gap from
`log n` to `log pₙ` gives a relative error tending to zero. The bounds on the mean
normalized gap then make the mean absolute error tend to zero. This controls the
natural density of large discrepancies and the averages of all Lipschitz tests.
-/

open Asymptotics Filter Finset Real
open scoped NNReal Topology

namespace ErdosSwarm.Erdos5

/-- The mean absolute difference between the two gap normalizations tends to zero. -/
theorem tendsto_mean_abs_primeNormalizedGap_sub :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|) / (N : ℝ)) atTop (𝓝 0) := by
  let g := _root_.Erdos5.normalizedGap
  let r := fun n : ℕ => log (Nat.nth Nat.Prime n : ℝ) / log n
  have hrel : (fun n => |primeNormalizedGap n - g n|) =o[atTop] g := by
    refine isLittleO_iff_exists_eq_mul.2 ⟨fun n => |(r n)⁻¹ - 1|, ?_, ?_⟩
    · simpa [r] using ((tendsto_log_nth_prime_div_log.inv₀ one_ne_zero).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).abs
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
      have hl : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hn)).ne'
      have hgap : primeNormalizedGap n = g n / r n := (div_div_div_cancel_right₀ hl _ _).symm
      calc
        |primeNormalizedGap n - g n| = |((r n)⁻¹ - 1) * g n| := by
          rw [hgap, div_eq_mul_inv]
          ring_nf
        _ = |(r n)⁻¹ - 1| * g n := by
          rw [abs_mul, abs_of_nonneg (_root_.Erdos5.normalizedGap_nonneg n)]
  obtain ⟨a, ha, b, _, hb⟩ := eventually_normalizedGapMean_bounds
  have hbnd : ∀ᶠ N : ℕ in atTop,
      a * N ≤ ∑ n ∈ range N, g n ∧ ∑ n ∈ range N, g n ≤ b * N := by
    filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with N hN hpos
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hpos
    exact ⟨(le_div_iff₀ hNr).mp hN.1, (div_le_iff₀ hNr).mp hN.2⟩
  have hlarge : Tendsto (fun N => ∑ n ∈ range N, g n) atTop atTop :=
    tendsto_atTop_mono' atTop (hbnd.mono fun _ h => h.1)
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  apply IsLittleO.tendsto_div_nhds_zero
  apply (hrel.sum_range _root_.Erdos5.normalizedGap_nonneg hlarge).trans_isBigO
  refine isBigO_iff.2 ⟨b, hbnd.mono fun N h => ?_⟩
  have hsum : 0 ≤ ∑ n ∈ range N, g n := sum_nonneg fun n _ => _root_.Erdos5.normalizedGap_nonneg n
  simpa only [Real.norm_of_nonneg hsum, Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    using h.2

/-- Indices where the absolute discrepancy is at least a fixed positive tolerance
have natural density zero. -/
theorem hasDensity_zero_abs_primeNormalizedGap_sub {ε : ℝ} (hε : 0 < ε) :
    Set.HasDensity {n : ℕ | ε ≤ |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|} 0 := by
  classical
  let d := fun n => |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|
  have hcount (N : ℕ) :
      (((range N).filter fun n => ε ≤ d n).card : ℝ) * ε ≤ ∑ n ∈ range N, d n := by
    rw [← nsmul_eq_mul]
    exact (card_nsmul_le_sum _ d ε (fun _ hn => (mem_filter.mp hn).2)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => abs_nonneg _))
  unfold Set.HasDensity
  refine squeeze_zero (fun N => by rw [partialDensity_univ_eq]; positivity) (fun N => ?_)
    (by simpa using tendsto_mean_abs_primeNormalizedGap_sub.div_const ε)
  rw [partialDensity_univ_eq, div_right_comm]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hε).2 (hcount N)) (Nat.cast_nonneg N)

/-- Every Lipschitz real test gives asymptotically equal prefix averages for the two
normalizations. The test may be unbounded. -/
theorem tendsto_lipschitz_gapMean_sub {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, f (primeNormalizedGap n)) / (N : ℝ) -
      (∑ n ∈ range N, f (_root_.Erdos5.normalizedGap n)) / (N : ℝ)) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ => abs_nonneg _) (fun N => ?_)
    (by simpa using tendsto_mean_abs_primeNormalizedGap_sub.const_mul (K : ℝ))
  simp only [Function.comp_apply]
  rw [← sub_div, ← sum_sub_distrib, abs_div, Nat.abs_cast, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun n _ => by
    simpa only [Real.dist_eq] using hf.dist_le_mul (primeNormalizedGap n) (_root_.Erdos5.normalizedGap n)

end ErdosSwarm.Erdos5
