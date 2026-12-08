import ErdosSwarm.Erdos5PrefixMeanFrequency
import ErdosSwarm.Erdos5Lower
import ErdosSwarm.Erdos5ChebyshevWindows

/-!
# Erdős #5: prefix means at most `1 + ε` in every large multiplicative window

For each `ε > 0` there is `D > 1` such that, for all large `X`, some `N ∈ [X, D X]` has
`p_N / (N log N) ≤ 1 + ε`, and some `N ∈ [X, D X]` has normalized-gap prefix mean `≤ 1 + ε`
(`exists_mul_window_nth_prime_div_le`, `exists_mul_window_normalizedGapMean_le`).

The proof first assumes the window form of the lower Chebyshev bound: for each `δ > 0` there is
`d > 1` such that every interval `(X, d X]` with `X ≥ 1` contains some `y` with
`(1 - δ) y ≤ ψ(y)` (the `_of_psi` theorems). That hypothesis is the lower half of the accepted
`exists_mul_window_psi_bounds` (`Erdos5ChebyshevWindows`), which makes the windows unconditional.

Take `y ∈ (p_X, d p_X]` with `(1 - δ) y ≤ ψ(y)` and let `n + 1 = π(y)`. Then `X ≤ n` because
`p_X ≤ y`, and `(1 - δ) p_n ≤ (n + 1) log p_(n+1)` (`one_sub_mul_nth_prime_le`). The comparison
factor `((n + 1) / n) (log p_(n+1) / log n)` tends to one. For the upper end, the elementary
bounds `c n log n ≤ p_n` (`le_nth_prime`) and `p_X ≤ C X log X` (`nth_prime_le`) give
`c n log n ≤ p_n ≤ y ≤ d p_X ≤ d C X log X`. Since `log X ≤ log n`, this yields
`n ≤ (d C / c) X`. The null difference between the prefix mean and `p_N / (N log N)`
(`tendsto_normalizedGapMean_sub_primeRatio`) transfers the bound to the prefix means.
-/

open Filter Real
open scoped Topology

namespace ErdosSwarm.Erdos5

/-- From `(1 - δ) p_n ≤ (n + 1) log p_(n+1)`, the ratio `p_n / (n log n)` is at most the
comparison factor `((n + 1) / n) (log p_(n+1) / log n)` divided by `1 - δ`. -/
theorem nth_prime_div_le_comparison_of_le {δ : ℝ} (hδ1 : δ < 1) {n : ℕ} (hn : 2 ≤ n)
    (key : (1 - δ) * (Nat.nth Nat.Prime n : ℝ) ≤
      ((n : ℝ) + 1) * log (Nat.nth Nat.Prime (n + 1) : ℝ)) :
    (Nat.nth Nat.Prime n : ℝ) / (n * log n) ≤
      ((n : ℝ) + 1) / n * (log (Nat.nth Nat.Prime (n + 1) : ℝ) / log (n : ℝ)) / (1 - δ) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hL := log_pos hn1
  have h1δ : 0 < 1 - δ := by linarith
  rw [show ((n : ℝ) + 1) / n * (log (Nat.nth Nat.Prime (n + 1) : ℝ) / log (n : ℝ)) / (1 - δ)
      = (((n : ℝ) + 1) * log (Nat.nth Nat.Prime (n + 1) : ℝ) / (1 - δ)) / (n * log n) by
    field_simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ h1δ]
  linarith

/-- Window lower Chebyshev bounds give, for each `ε > 0`, a factor `D > 1` such that every
large window `[X, D X]` contains some `N` with `p_N / (N log N) ≤ 1 + ε`. -/
theorem exists_mul_window_nth_prime_div_le_of_psi
    (hW : ∀ δ > (0 : ℝ), ∃ d : ℕ, 1 < d ∧ ∀ X : ℕ, 1 ≤ X →
      ∃ y ∈ Finset.Ioc X (d * X), (1 - δ) * y ≤ Chebyshev.psi y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      (Nat.nth Nat.Prime N : ℝ) / (N * log N) ≤ 1 + ε := by
  set δ : ℝ := ε / (2 * (1 + ε)) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδdef, div_lt_one (by positivity)]
    linarith
  have hδ2 : 1 / (1 - δ) < 1 + ε := by
    have h1 : 0 < 1 - δ := by linarith
    rw [div_lt_iff₀ h1, hδdef]
    field_simp
    nlinarith
  have hev := (tendsto_succ_div_mul_log_nth_prime_succ_div_log.div_const (1 - δ)).eventually
    (gt_mem_nhds hδ2)
  obtain ⟨d, -, hd⟩ := hW δ hδ0
  obtain ⟨C, hC⟩ := nth_prime_le
  obtain ⟨c, hc0, hc⟩ := le_nth_prime
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hev.and hc)
  refine ⟨⌈(d : ℝ) * C / c⌉₊ + 2, by omega, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (max n₀ 2)] with X hXC hX
  have hX2 : 2 ≤ X := le_of_max_le_right hX
  have hXn₀ : n₀ ≤ X := le_of_max_le_left hX
  obtain ⟨y, hy, hyψ⟩ := hd (Nat.nth Nat.Prime X) (Nat.prime_nth_prime X).one_lt.le
  rw [Finset.mem_Ioc] at hy
  have hXy : X < Nat.primeCounting y := lt_primeCounting_of_nth_prime_le hy.1.le
  obtain ⟨n, hn⟩ : ∃ n, Nat.primeCounting y = n + 1 := ⟨Nat.primeCounting y - 1, by omega⟩
  have hXn : X ≤ n := by omega
  have key := one_sub_mul_nth_prime_le hδ1 hyψ hn
  obtain ⟨hpn, -⟩ := nth_prime_le_and_lt_of_primeCounting hn
  obtain ⟨hevn, hcn⟩ := hn₀ n (hXn₀.trans hXn)
  refine ⟨n, Finset.mem_Icc.2 ⟨hXn, ?_⟩, ?_⟩
  · have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX2
    have hLX : 0 < log (X : ℝ) := log_pos (by linarith)
    have hlogle : log (X : ℝ) ≤ log (n : ℝ) :=
      log_le_log (by linarith) (by exact_mod_cast hXn)
    have hpn' : (Nat.nth Nat.Prime n : ℝ) ≤ y := by exact_mod_cast hpn
    have hy' : (y : ℝ) ≤ d * Nat.nth Nat.Prime X := by exact_mod_cast hy.2
    have h1 : c * n * log (X : ℝ) ≤ d * C * X * log X :=
      calc c * n * log (X : ℝ) ≤ c * n * log n := by gcongr
        _ ≤ Nat.nth Nat.Prime n := hcn
        _ ≤ y := hpn'
        _ ≤ d * Nat.nth Nat.Prime X := hy'
        _ ≤ d * (C * X * log X) := by gcongr
        _ = d * C * X * log X := by ring
    have h2 : c * n ≤ d * C * X := le_of_mul_le_mul_right h1 hLX
    have h3 : (n : ℝ) ≤ d * C / c * X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      linarith
    have h4 : (d : ℝ) * C / c * X ≤ (⌈(d : ℝ) * C / c⌉₊ : ℝ) * X :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    have h5 : (n : ℝ) ≤ ((⌈(d : ℝ) * C / c⌉₊ + 2 : ℕ) : ℝ) * X := by
      push_cast
      nlinarith
    exact_mod_cast h5
  · exact (nth_prime_div_le_comparison_of_le hδ1 (hX2.trans hXn) key).trans hevn.le

/-- Window lower Chebyshev bounds give, for each `ε > 0`, a factor `D > 1` such that every
large window `[X, D X]` contains a prefix with normalized-gap mean at most `1 + ε`. -/
theorem exists_mul_window_normalizedGapMean_le_of_psi
    (hW : ∀ δ > (0 : ℝ), ∃ d : ℕ, 1 < d ∧ ∀ X : ℕ, 1 ≤ X →
      ∃ y ∈ Finset.Ioc X (d * X), (1 - δ) * y ≤ Chebyshev.psi y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      normalizedGapMean N ≤ 1 + ε := by
  obtain ⟨D, hD, h⟩ := exists_mul_window_nth_prime_div_le_of_psi hW (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_normalizedGapMean_sub_primeRatio.eventually
    (gt_mem_nhds (half_pos hε)))
  refine ⟨D, hD, ?_⟩
  filter_upwards [h, eventually_ge_atTop N₀] with X hX hXN
  obtain ⟨N, hN, hr⟩ := hX
  refine ⟨N, hN, ?_⟩
  have := hN₀ N (hXN.trans (Finset.mem_Icc.1 hN).1)
  linarith

/-- The lower window Chebyshev bound, read off from `exists_mul_window_psi_bounds`. -/
theorem exists_mul_window_psi_lower : ∀ δ > (0 : ℝ), ∃ d : ℕ, 1 < d ∧ ∀ X : ℕ, 1 ≤ X →
    ∃ y ∈ Finset.Ioc X (d * X), (1 - δ) * y ≤ Chebyshev.psi y := fun _ hδ => by
  obtain ⟨D, hD, hw⟩ := exists_mul_window_psi_bounds hδ
  exact ⟨D, hD, fun X hX => (hw X hX).1⟩

/-- For each `ε > 0` there is `D > 1` such that every large window `[X, D X]` contains some `N`
with `p_N / (N log N) ≤ 1 + ε`. -/
theorem exists_mul_window_nth_prime_div_le {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N) ≤ 1 + ε :=
  exists_mul_window_nth_prime_div_le_of_psi exists_mul_window_psi_lower hε

/-- For each `ε > 0` there is `D > 1` such that every large window `[X, D X]` contains a prefix
with normalized-gap mean at most `1 + ε`. -/
theorem exists_mul_window_normalizedGapMean_le {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      normalizedGapMean N ≤ 1 + ε :=
  exists_mul_window_normalizedGapMean_le_of_psi exists_mul_window_psi_lower hε

end ErdosSwarm.Erdos5
