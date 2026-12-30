import ErdosSwarm.Erdos30Lower

/-!
# Erdős Problem 30: the lower half from short gaps between primes

If every large `x` has a prime in `[x - C * x ^ θ, x]`, then `h N ≥ √N - C' * N ^ (θ / 2)` for all
large `N`. This makes `singer_of_relative_prime_intervals` quantitative. So if prime gaps are
`O(x ^ θ)` for every `θ > 0`, then the conjecture `h N = √N + O(N ^ ε)` is equivalent to its upper
half `h N ≤ √N + O(N ^ ε)`.

The hypotheses on primes are not proved here, so these results are conditional. The file gives no new
unconditional bound for `h`.
-/

namespace ErdosSwarm.Erdos30

open Asymptotics Filter

local notation "h" => _root_.Erdos30.h

/-- A prime in `[x - C * x ^ θ, x]` for all large `x` gives `h N ≥ √N - C' * N ^ (θ / 2)` for all
large `N`. -/
theorem exists_eventually_sqrt_sub_le_h_of_prime_gaps {θ : ℝ} (hθ : 0 ≤ θ)
    (hprimes : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ x - C * x ^ θ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, Real.sqrt N - C * (N : ℝ) ^ (θ / 2) ≤ (h N : ℝ) := by
  obtain ⟨C, hC⟩ := hprimes
  refine ⟨|C| * 2 ^ θ, ?_⟩
  have hx : Tendsto (fun N : ℕ => Real.sqrt N + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hx.eventually hC, eventually_ge_atTop 1] with N ⟨p, hp, hlo, hhi⟩ hN
  have hs : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast hN)
  have hcast : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hsq : (p - 1) ^ 2 ≤ N := by
    have h1 : ((p - 1 : ℕ) : ℝ) ≤ Real.sqrt N := by rw [hcast]; linarith
    exact_mod_cast (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).1 h1
  have hh : ((p - 1 : ℕ) : ℝ) ≤ h N := Nat.cast_le.2 (pred_prime_le_h_of_sq_le p N hp hsq)
  have hpow : (Real.sqrt N + 1) ^ θ ≤ 2 ^ θ * (N : ℝ) ^ (θ / 2) := by
    calc (Real.sqrt N + 1) ^ θ ≤ (2 * Real.sqrt N) ^ θ :=
          Real.rpow_le_rpow (by positivity) (by linarith) hθ
      _ = 2 ^ θ * (N : ℝ) ^ (θ / 2) := by
          rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 2
          ring
  have hmul : C * (Real.sqrt N + 1) ^ θ ≤ |C| * 2 ^ θ * (N : ℝ) ^ (θ / 2) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hpow (abs_nonneg C))
  rw [hcast] at hh
  linarith

/-- If prime gaps are `O(x ^ θ)` for every `θ > 0`, then the conjecture in Problem 30 is equivalent to
its upper half. -/
theorem forall_isBigO_h_sub_sqrt_iff_upper_of_prime_gaps
    (hprimes : ∀ θ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ x - C * x ^ θ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x) :
    (∀ ε > (0 : ℝ), (fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε) ↔
      ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, (h N : ℝ) ≤ Real.sqrt N + C * (N : ℝ) ^ ε := by
  refine forall₂_congr fun ε hε => ⟨fun H => ?_, fun ⟨C, hC⟩ => ?_⟩
  · obtain ⟨C, hC⟩ := H.bound
    refine ⟨C, hC.mono fun N hN => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hN
    linarith [le_abs_self ((h N : ℝ) - Real.sqrt N)]
  · obtain ⟨D, hD⟩ := exists_eventually_sqrt_sub_le_h_of_prime_gaps (θ := 2 * ε) (by positivity)
      (hprimes (2 * ε) (by positivity))
    rw [mul_div_cancel_left₀ ε two_ne_zero] at hD
    refine IsBigO.of_bound (max C D) ?_
    filter_upwards [hC, hD] with N h1 h2
    have h0 : (0 : ℝ) ≤ (N : ℝ) ^ ε := by positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg h0, abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_right (le_max_right C D) h0]
    · linarith [mul_le_mul_of_nonneg_right (le_max_left C D) h0]

end ErdosSwarm.Erdos30
