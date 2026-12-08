import ErdosSwarm.Erdos5ChebyshevWindows
import ErdosSwarm.Erdos5PrefixMeanFrequency

/-!
# Lower bounds for normalized prime-gap means in multiplicative windows

For each `ε > 0`, all sufficiently large intervals `[X, D X]` contain an index where
the normalized-gap prefix mean is at least `1 - ε`, for a dilation `D` depending only on
`ε`. We first prove the same bound for `p_N / (N log N)`.

Take a point `y` in the upper Chebyshev window above `p_X`. Abel summation gives
`π(y) log y - ψ(y) = o(y)`, so `π(y) log y ≤ (1 + ε) y`. The prime indexed by
`π(y)` is strictly above `y`. The same estimate controls the index, since
`y ≤ d p_X` and `p_X ≤ C X log X`. The elementary mean–prime ratio comparison
then transfers the window to the normalized gaps.
-/

open Filter Real
open scoped Topology

namespace ErdosSwarm.Erdos5

/-- Abel summation compares the prime count and the Chebyshev function with error `o(y)`. -/
theorem tendsto_primeCounting_mul_log_sub_psi_div :
    Tendsto (fun y : ℕ =>
      ((Nat.primeCounting y : ℝ) * log y - Chebyshev.psi y) / y) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have herr := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.integral_theta_div_log_sq_isLittleO.bound (half_pos hε))
  filter_upwards [herr, eventually_ge_atTop (2 : ℕ)] with y hy hy2
  have hy2' : (2 : ℝ) ≤ y := by exact_mod_cast hy2
  have hy0 : (0 : ℝ) < y := by linarith
  have hlog : 0 < log (y : ℝ) := log_pos (by linarith)
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hy2'
  rw [Nat.floor_natCast] at hpi
  have hi : (∫ t in (2 : ℝ)..y, Chebyshev.theta t / (t * log t ^ 2)) ≤
      ε / 2 * (y / log y) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hy0.le hlog.le)] using hy
  have hup : (Nat.primeCounting y : ℝ) * log y ≤ Chebyshev.theta y + ε / 2 * y := by
    rw [hpi, add_mul, div_mul_cancel₀ _ hlog.ne']
    apply add_le_add le_rfl
    simpa only [mul_assoc, div_mul_cancel₀ _ hlog.ne'] using mul_le_mul_of_nonneg_right hi hlog.le
  have hnonneg := sub_nonneg.mpr (Chebyshev.psi_le_primeCounting_mul_log y)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnonneg hy0.le), div_lt_iff₀ hy0]
  linarith [Chebyshev.theta_le_psi y, mul_pos hε hy0]

/-- Every sufficiently large multiplicative window contains an index with prime ratio at
least `1 - ε`. -/
theorem exists_mul_window_le_nth_prime_div {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      1 - ε ≤ (Nat.nth Nat.Prime N : ℝ) / (N * log N) := by
  obtain ⟨d, -, hw⟩ := exists_mul_window_psi_bounds (half_pos hε)
  obtain ⟨C, hC⟩ := nth_prime_le
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp
    (tendsto_primeCounting_mul_log_sub_psi_div.eventually (gt_mem_nhds (half_pos hε)))
  let D := ⌈(1 + ε) * d * C⌉₊ + 2
  have hD : 1 < D := by simp [D]
  refine ⟨D, hD, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (max y₀ 2)] with X hCX hX
  obtain ⟨y, hy, hψ⟩ := (hw (Nat.nth Nat.Prime X) (Nat.prime_nth_prime X).one_lt.le).2
  rw [Finset.mem_Ioc] at hy
  have hXy : X ≤ y := by
    have := Nat.add_two_le_nth_prime X
    omega
  have hXm := lt_primeCounting_of_nth_prime_le hy.1.le
  obtain ⟨n, hn⟩ : ∃ n, Nat.primeCounting y = n + 1 :=
    ⟨Nat.primeCounting y - 1, by omega⟩
  obtain ⟨hprev, hnext⟩ := nth_prime_le_and_lt_of_primeCounting hn
  let m := Nat.primeCounting y
  have hmy : m ≤ y := by
    have := Nat.add_two_le_nth_prime n
    dsimp [m]
    omega
  have hpm : (y : ℝ) ≤ Nat.nth Nat.Prime m := by
    dsimp [m]
    rw [hn]
    exact_mod_cast hnext.le
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast le_of_max_le_right hX
  have hlogX : 0 < log (X : ℝ) := log_pos (by linarith)
  have hXyr : (X : ℝ) ≤ y := by exact_mod_cast hXy
  have hXmr : (X : ℝ) < m := by exact_mod_cast hXm
  have hmr : (0 : ℝ) < m := by linarith
  have hyr : (0 : ℝ) < y := by linarith
  have hlogm : 0 < log (m : ℝ) := log_pos (by linarith)
  have herr := (div_lt_iff₀ hyr).mp (hy₀ y ((le_of_max_le_left hX).trans hXy))
  have hmass : (m : ℝ) * log y ≤ (1 + ε) * y := by
    dsimp [m]
    linarith
  refine ⟨m, Finset.mem_Icc.mpr ⟨hXm.le, ?_⟩, ?_⟩
  · have hy' : (y : ℝ) ≤ d * Nat.nth Nat.Prime X := by exact_mod_cast hy.2
    have hscale : (m : ℝ) * log X ≤ (1 + ε) * d * C * X * log X := calc
      (m : ℝ) * log X ≤ m * log y := by
        gcongr
      _ ≤ (1 + ε) * y := hmass
      _ ≤ (1 + ε) * (d * Nat.nth Nat.Prime X) := by gcongr
      _ ≤ (1 + ε) * (d * (C * X * log X)) := by gcongr
      _ = _ := by ring
    have hle := le_of_mul_le_mul_right hscale hlogX
    have hD : (1 + ε) * d * C ≤ (D : ℝ) := by
      dsimp [D]
      push_cast
      linarith [Nat.le_ceil ((1 + ε) * d * C)]
    exact_mod_cast hle.trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg X))
  · have hmul : (m : ℝ) * log m ≤ (1 + ε) * Nat.nth Nat.Prime m := calc
      (m : ℝ) * log m ≤ m * log y := by
        gcongr
      _ ≤ (1 + ε) * y := hmass
      _ ≤ _ := by gcongr
    have h1 : 0 < 1 + ε := by linarith
    calc 1 - ε ≤ 1 / (1 + ε) := by
          rw [le_div_iff₀ h1]
          nlinarith [sq_nonneg ε]
      _ ≤ (Nat.nth Nat.Prime m : ℝ) / (m * log m) := by
        rw [div_le_div_iff₀ h1 (mul_pos hmr hlogm)]
        linarith

/-- The same lower window for the mean of the first `N` normalized prime gaps. -/
theorem exists_mul_window_le_normalizedGapMean {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      1 - ε ≤ normalizedGapMean N := by
  obtain ⟨D, hD, hw⟩ := exists_mul_window_le_nth_prime_div (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (tendsto_normalizedGapMean_sub_primeRatio.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos hε))))
  refine ⟨D, hD, ?_⟩
  filter_upwards [hw, eventually_ge_atTop N₀] with X hX hX₀
  obtain ⟨N, hN, hr⟩ := hX
  refine ⟨N, hN, ?_⟩
  have := hN₀ N (hX₀.trans (Finset.mem_Icc.mp hN).1)
  linarith

end ErdosSwarm.Erdos5
