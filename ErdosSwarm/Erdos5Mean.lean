import ErdosSwarm.Erdos5
import ErdosSwarm.Erdos5Lower
import ErdosSwarm.Erdos5Telescope
import FormalConjectures.ErdosProblems.«5»
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The mean normalized prime gap

The mean of the first `N` normalized gaps differs from `p_N / (N log N)` by a quantity
tending to zero. Before division by `N`, each increment of the error for `n ≥ 2` is
`p_(n+1) (1 / log n - 1 / log (n+1))`. The Chebyshev upper bound makes these increments
tend to zero, so their Cesàro mean tends to zero as well.
-/

open Filter Finset Real
open scoped Topology

namespace ErdosSwarm.Erdos5

/-- The arithmetic mean of the normalized prime gaps with indices in `[0, N)`. -/
noncomputable def normalizedGapMean (N : ℕ) : ℝ :=
  (∑ n ∈ range N, _root_.Erdos5.normalizedGap n) / N

private noncomputable def gapSumError (N : ℕ) : ℝ :=
  (∑ n ∈ range N, _root_.Erdos5.normalizedGap n) - (Nat.nth Nat.Prime N : ℝ) / log N

private theorem gapSumError_step_bounds {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C)
    (hp : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ C * (n + 1 : ℕ) * log (n + 1 : ℕ)) :
    0 ≤ gapSumError (n + 1) - gapSumError n ∧
      gapSumError (n + 1) - gapSumError n ≤ 2 * C / log n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hL := log_pos hn1
  have hM : 0 < log ((n : ℝ) + 1) := log_pos (by linarith)
  have hd : 0 ≤ log ((n : ℝ) + 1) - log n := sub_nonneg.mpr (log_le_log hn0 (by linarith))
  have hd' : log ((n : ℝ) + 1) - log n ≤ 1 / n := by
    rw [← log_div (by positivity) hn0.ne']
    calc
      log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
        log_le_sub_one_of_pos (by positivity)
      _ = 1 / n := by field_simp; ring
  have htel (k : ℕ) : (Nat.nth Nat.Prime k : ℝ) = (∑ i ∈ range k, (primeGap i : ℝ)) + 2 := by
    rw [← Nat.cast_sum, sum_primeGap, Nat.cast_sub (Nat.prime_nth_prime k).two_le]
    ring
  have heq : gapSumError (n + 1) - gapSumError n =
      (Nat.nth Nat.Prime (n + 1) : ℝ) / log ((n : ℝ) + 1) *
      (log ((n : ℝ) + 1) - log n) / log n := by
    simp only [gapSumError, htel, sum_range_succ, _root_.Erdos5.normalizedGap, Nat.cast_add_one]
    field_simp
    ring
  rw [heq]
  push_cast at hp
  refine ⟨by positivity, (div_le_div_iff_of_pos_right hL).2 ?_⟩
  calc
    _ ≤ (C * ((n : ℝ) + 1)) * (1 / n) :=
      mul_le_mul ((div_le_iff₀ hM).2 hp) hd' hd (by positivity)
    _ ≤ 2 * C := by
      rw [mul_one_div, div_le_iff₀ hn0]
      nlinarith [mul_nonneg hC (sub_nonneg.mpr hn1.le)]

/-- The average normalized gap and the normalized indexed prime differ by a null sequence. -/
theorem tendsto_normalizedGapMean_sub_primeRatio :
    Tendsto (fun N : ℕ => normalizedGapMean N - (Nat.nth Nat.Prime N : ℝ) / (N * log N))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := nth_prime_le
  have hb : ∀ᶠ n : ℕ in atTop, 0 ≤ gapSumError (n + 1) - gapSumError n ∧
      gapSumError (n + 1) - gapSumError n ≤ 2 * |C| / log n := by
    filter_upwards [eventually_ge_atTop 2, (tendsto_add_atTop_nat 1).eventually hC] with n hn hp
    apply gapSumError_step_bounds hn (abs_nonneg C)
    exact hp.trans (by gcongr; exact le_abs_self _)
  have ht : Tendsto (fun n : ℕ => gapSumError (n + 1) - gapSumError n) atTop (𝓝 0) := by
    apply squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
    have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
      hlog.inv_tendsto_atTop.const_mul (2 * |C|)
  apply ht.cesaro.congr
  intro N
  rw [sum_range_sub]
  simp only [gapSumError, normalizedGapMean, sum_range_zero, Nat.cast_zero, log_zero,
    div_zero, sub_zero]
  ring

/-- The empirical mean tends to `L` precisely when the indexed prime divided by `N log N` does. -/
theorem tendsto_normalizedGapMean_iff (L : ℝ) :
    Tendsto normalizedGapMean atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ => (Nat.nth Nat.Prime N : ℝ) / (N * log N)) atTop (𝓝 L) := by
  constructor
  · intro h
    simpa only [Pi.sub_apply, sub_sub_cancel, sub_zero] using
      h.sub tendsto_normalizedGapMean_sub_primeRatio
  · intro h
    simpa only [Pi.add_apply, sub_add_cancel, zero_add] using
      tendsto_normalizedGapMean_sub_primeRatio.add h

/-- Chebyshev's bounds give uniform positive lower and upper bounds for the empirical mean. -/
theorem eventually_normalizedGapMean_bounds :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      a ≤ normalizedGapMean N ∧ normalizedGapMean N ≤ b := by
  obtain ⟨a, ha, hlo⟩ := le_nth_prime
  obtain ⟨b, hhi⟩ := nth_prime_le
  have herr := tendsto_normalizedGapMean_sub_primeRatio
  refine ⟨a / 2, by positivity, |b| + 1, by positivity, ?_⟩
  filter_upwards [hlo, hhi, eventually_gt_atTop (1 : ℕ),
    herr.eventually_const_lt (show -(a / 2) < 0 by linarith),
    herr.eventually_lt_const zero_lt_one] with N hl hu hN he hf
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hden : 0 < (N : ℝ) * log N := mul_pos (zero_lt_one.trans hNr) (log_pos hNr)
  have hl' : a ≤ (Nat.nth Nat.Prime N : ℝ) / (N * log N) :=
    (le_div_iff₀ hden).2 (by simpa only [mul_assoc] using hl)
  have hu' : (Nat.nth Nat.Prime N : ℝ) / (N * log N) ≤ b :=
    (div_le_iff₀ hden).2 (by simpa only [mul_assoc] using hu)
  constructor <;> linarith [le_abs_self b]

end ErdosSwarm.Erdos5
