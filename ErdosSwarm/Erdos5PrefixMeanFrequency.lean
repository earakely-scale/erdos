import ErdosSwarm.Erdos5Mean
import ErdosSwarm.Erdos5Normalization
import ErdosSwarm.Erdos5ChebyshevOscillation
import Mathlib.NumberTheory.Chebyshev

/-!
# Erdős Problem 5: normalized prime ratios and gap means below `1 + ε` infinitely often

If `(1 - ε) X ≤ ψ(X)` holds for infinitely many `X` for each `ε > 0`, then for each `ε > 0`
infinitely many `n` satisfy `p_n / (n log n) ≤ 1 + ε`. Take a good `X` and let `n + 1 = π(X)`.
Then `p_n ≤ X < p_(n+1)` and `ψ(X) ≤ π(X) log X`, so
`(1 - ε) p_n ≤ (n + 1) log p_(n+1)`. Both `(n + 1) / n` and `log p_(n+1) / log n` tend to one.
The accepted comparison of the gap mean with `p_N / (N log N)` then gives the same one-sided
frequency statement for the prefix means of the normalized gaps.

The hypothesis is supplied unconditionally by `frequently_one_sub_mul_le_psi`
(`ErdosSwarm.Erdos5ChebyshevOscillation`), which derives it from Chebyshev's factorial identity
and Stirling's formula, so neither conclusion uses the prime number theorem.
-/

open Filter Real
open scoped Topology

namespace ErdosSwarm.Erdos5

/-- `log p_(n+1) / log n → 1`. -/
theorem tendsto_log_nth_prime_succ_div_log :
    Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime (n + 1) : ℝ) / log (n : ℝ)) atTop (𝓝 1) := by
  have h1 := tendsto_log_nth_prime_div_log.comp (tendsto_add_atTop_nat 1)
  have hlog : Tendsto (fun n : ℕ => log ((n + 1 : ℕ) : ℝ) / log (n : ℝ)) atTop (𝓝 1) := by
    have hl : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsmall : Tendsto (fun n : ℕ => (1 / (n : ℝ)) / log (n : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa [div_eq_mul_inv] using h0.mul (hl.inv_tendsto_atTop)
    have hsq : Tendsto (fun n : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsq (by simpa using hsq.add hsmall) ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
      have hn' : (1 : ℝ) < n := by exact_mod_cast hn
      have hL := log_pos hn'
      rw [le_div_iff₀ hL, one_mul]
      exact log_le_log (by linarith) (by push_cast; linarith)
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
      have hn' : (1 : ℝ) < n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hL := log_pos hn'
      have hd : log ((n : ℝ) + 1) - log n ≤ 1 / n := by
        rw [← log_div (by positivity) hn0.ne']
        calc
          log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
            log_le_sub_one_of_pos (by positivity)
          _ = 1 / n := by field_simp; ring
      push_cast
      rw [div_le_iff₀ hL, add_mul, one_mul, div_mul_cancel₀ _ hL.ne']
      rw [one_div] at hd
      linarith
  have hmul := h1.mul hlog
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hL1 : log ((n + 1 : ℕ) : ℝ) ≠ 0 := (log_pos (by push_cast; linarith)).ne'
  simp only [Function.comp_apply]
  field_simp

/-- The comparison factor `((n + 1) / n) · (log p_(n+1) / log n)` tends to one. -/
theorem tendsto_succ_div_mul_log_nth_prime_succ_div_log :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n *
      (log (Nat.nth Nat.Prime (n + 1) : ℝ) / log (n : ℝ))) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0 :
      Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  simpa using h.mul tendsto_log_nth_prime_succ_div_log

/-- If `X` has `p_m ≤ X`, then the prime count `π(X)` exceeds `m`. -/
theorem lt_primeCounting_of_nth_prime_le {m X : ℕ} (h : Nat.nth Nat.Prime m ≤ X) :
    m < Nat.primeCounting X := by
  by_contra! hle
  have := (Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1 hle
  omega

/-- With `n + 1 = π(X)`, the primes `p_n ≤ X < p_(n+1)` bracket `X`. -/
theorem nth_prime_le_and_lt_of_primeCounting {n X : ℕ} (h : Nat.primeCounting X = n + 1) :
    Nat.nth Nat.Prime n ≤ X ∧ X < Nat.nth Nat.Prime (n + 1) := by
  constructor
  · have : n < Nat.count Nat.Prime (X + 1) := by
      change n < Nat.primeCounting X
      omega
    have := Nat.nth_lt_of_lt_count this
    omega
  · have : Nat.count Nat.Prime (X + 1) ≤ n + 1 := by
      change Nat.primeCounting X ≤ n + 1
      omega
    have := (Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).1 this
    omega

/-- A good `X` with `(1 - δ) X ≤ ψ(X)` bounds the prime `p_n` below it, where `n + 1 = π(X)`. -/
theorem one_sub_mul_nth_prime_le {δ : ℝ} (hδ : δ < 1) {n X : ℕ}
    (hX : (1 - δ) * X ≤ Chebyshev.psi X) (hn : Nat.primeCounting X = n + 1) :
    (1 - δ) * (Nat.nth Nat.Prime n : ℝ) ≤
      ((n : ℝ) + 1) * log (Nat.nth Nat.Prime (n + 1) : ℝ) := by
  obtain ⟨hle, hlt⟩ := nth_prime_le_and_lt_of_primeCounting hn
  have hψ := Chebyshev.psi_le_primeCounting_mul_log X
  rw [hn] at hψ
  push_cast at hψ
  have hX0 : 0 < X := lt_of_lt_of_le (Nat.prime_nth_prime n).pos hle
  have hlog : log (X : ℝ) ≤ log (Nat.nth Nat.Prime (n + 1) : ℝ) :=
    log_le_log (by exact_mod_cast hX0) (by exact_mod_cast hlt.le)
  have hle' : (Nat.nth Nat.Prime n : ℝ) ≤ X := by exact_mod_cast hle
  calc
    (1 - δ) * (Nat.nth Nat.Prime n : ℝ) ≤ (1 - δ) * X :=
      mul_le_mul_of_nonneg_left hle' (by linarith)
    _ ≤ ((n : ℝ) + 1) * log (X : ℝ) := hX.trans hψ
    _ ≤ ((n : ℝ) + 1) * log (Nat.nth Nat.Prime (n + 1) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)

/-- Frequent lower Chebyshev bounds give `p_n / (n log n) ≤ 1 + ε` for infinitely many `n`. -/
theorem frequently_nth_prime_div_le_of_psi
    (hψ : ∀ ε > (0 : ℝ), ∃ᶠ X : ℕ in atTop, (1 - ε) * X ≤ Chebyshev.psi X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) / (n * log n) ≤ 1 + ε := by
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
  have hlim := (tendsto_succ_div_mul_log_nth_prime_succ_div_log.div_const (1 - δ))
  rw [one_div] at hδ2
  have hev := hlim.eventually (gt_mem_nhds (by rwa [one_div]))
  -- frequently along `n`, the bound `p_n / (n log n) ≤ f n / (1 - δ)` holds
  have hfreq : ∃ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) / (n * log n) ≤
      ((n : ℝ) + 1) / n * (log (Nat.nth Nat.Prime (n + 1) : ℝ) / log (n : ℝ)) / (1 - δ) := by
    rw [frequently_atTop]
    intro a
    obtain ⟨X, hXa, hX⟩ := frequently_atTop.1 (hψ δ hδ0) (Nat.nth Nat.Prime (a + 2))
    obtain ⟨n, hn⟩ : ∃ n, Nat.primeCounting X = n + 1 :=
      ⟨Nat.primeCounting X - 1, by
        have := lt_primeCounting_of_nth_prime_le hXa
        omega⟩
    have hna : a + 2 ≤ n := by
      have := lt_primeCounting_of_nth_prime_le hXa
      omega
    refine ⟨n, by omega, ?_⟩
    have key := one_sub_mul_nth_prime_le hδ1 hX hn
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
  refine (hfreq.and_eventually hev).mono fun n ⟨h1, h2⟩ => ?_
  exact h1.trans h2.le

/-- Frequent bounds on `p_N / (N log N)` transfer to the prefix means of the normalized gaps. -/
theorem frequently_normalizedGapMean_le_of_ratio {ε : ℝ} (hε : 0 < ε)
    (h : ∃ᶠ N : ℕ in atTop, (Nat.nth Nat.Prime N : ℝ) / (N * log N) ≤ 1 + ε / 2) :
    ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε := by
  have hev := tendsto_normalizedGapMean_sub_primeRatio.eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  refine (h.and_eventually hev).mono fun N ⟨h1, h2⟩ => ?_
  linarith

/-- Frequent lower Chebyshev bounds give prefix means `≤ 1 + ε` infinitely often. -/
theorem frequently_normalizedGapMean_le_of_psi
    (hψ : ∀ ε > (0 : ℝ), ∃ᶠ X : ℕ in atTop, (1 - ε) * X ≤ Chebyshev.psi X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε :=
  frequently_normalizedGapMean_le_of_ratio hε
    (frequently_nth_prime_div_le_of_psi hψ (by positivity))

/-- For every `ε > 0`, infinitely many `n` satisfy `p_n / (n log n) ≤ 1 + ε`. -/
theorem frequently_nth_prime_div_le {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) / (n * log n) ≤ 1 + ε :=
  frequently_nth_prime_div_le_of_psi (fun _ h => frequently_one_sub_mul_le_psi h) hε

/-- For every `ε > 0`, infinitely many prefix means of the normalized gaps are at most `1 + ε`. -/
theorem frequently_normalizedGapMean_le {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε :=
  frequently_normalizedGapMean_le_of_psi (fun _ h => frequently_one_sub_mul_le_psi h) hε

end ErdosSwarm.Erdos5
