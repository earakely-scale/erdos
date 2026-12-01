import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős Problem 5: elementary bounds on the primes

`nth_prime_le`: Chebyshev's lower bound on `π` gives `p_N ≤ C · N · log N` eventually.
-/

open Real Filter

namespace ErdosSwarm.Erdos5

/-- `π (p_N) = N + 1` (with `nth` 0-indexed, `p_0 = 2`). -/
theorem primeCounting_nth_prime (N : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime N) = N + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ,
    ← Nat.primeCounting', Nat.primeCounting'_nth_eq, if_pos (Nat.prime_nth_prime N)]

/-- The `N`-th prime is at most `C · N · log N` for large `N`. -/
theorem nth_prime_le : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    (Nat.nth Nat.Prime N : ℝ) ≤ C * N * Real.log N := by
  refine ⟨36, ?_⟩
  have hlog : ∀ᶠ x : ℝ in atTop, log x ≤ (log 2 / 4) * x := by
    have := isLittleO_log_id_atTop.bound (c := log 2 / 4) (by positivity)
    filter_upwards [this, eventually_ge_atTop 1] with x hx hx1
    simpa [abs_of_nonneg (log_nonneg hx1), abs_of_nonneg (by linarith : (0:ℝ) ≤ x)] using hx
  have htend : Tendsto (fun N : ℕ => ((Nat.nth Nat.Prime N : ℕ) : ℝ) + 1) atTop atTop := by
    have h1 : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
    exact tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp h1)
  filter_upwards [htend.eventually hlog, eventually_ge_atTop 4] with N hN hN4
  have hp2 : 2 ≤ Nat.nth Nat.Prime N := (Nat.prime_nth_prime N).two_le
  have hpi := Chebyshev.pi_ge (Nat.nth Nat.Prime N)
  rw [primeCounting_nth_prime] at hpi
  set p := Nat.nth Nat.Prime N
  have hp : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hN4' : (4:ℝ) ≤ N := by exact_mod_cast hN4
  have hlogp : 0 < log (p:ℝ) := log_pos (by linarith)
  have hl2 : 0.6931471803 < log 2 := Real.log_two_gt_d9
  push_cast at hpi hN
  rw [div_le_iff₀ hlogp] at hpi
  -- `p · log 2 / 2 ≤ (N + 1) · log p`
  have hA : (p:ℝ) * log 2 ≤ 2 * ((N + 1) * log p) := by nlinarith
  -- `log p ≤ 2 √p`, so `√p ≤ 6 (N + 1)`
  have hsq := log_le_rpow_div (x := (p:ℝ)) (by positivity) (one_half_pos)
  rw [← sqrt_eq_rpow] at hsq
  have hs : sqrt (p:ℝ) ^ 2 = p := sq_sqrt (by positivity)
  have hs0 : 0 < sqrt (p:ℝ) := sqrt_pos.2 (by linarith)
  have hs6 : sqrt (p:ℝ) ≤ 6 * (N + 1) := by
    have : sqrt (p:ℝ) * sqrt (p:ℝ) * log 2 ≤ 4 * (N + 1) * sqrt (p:ℝ) := by nlinarith
    nlinarith
  -- `p ≤ 64 N ^ 4`, so `log p ≤ 6 log 2 + 4 log N ≤ 7 log N`
  have hp64 : (p:ℝ) ≤ 2 ^ 6 * (N:ℝ) ^ 4 := by
    have h1 : (N:ℝ) + 1 ≤ (N:ℝ) ^ 2 := by nlinarith
    have h2 : (p:ℝ) ≤ 36 * ((N:ℝ) + 1) ^ 2 := by rw [← hs]; nlinarith
    have h3 : ((N:ℝ) + 1) ^ 2 ≤ (N:ℝ) ^ 4 := by
      calc ((N:ℝ) + 1) ^ 2 ≤ ((N:ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = (N:ℝ) ^ 4 := by ring
    nlinarith
  have hlogN : 2 * log 2 ≤ log (N:ℝ) := by
    rw [← log_rpow (by norm_num)]; exact log_le_log (by norm_num) (by norm_num; linarith)
  have hlp : log (p:ℝ) ≤ 7 * log (N:ℝ) := by
    have := log_le_log (by linarith) hp64
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at this
    push_cast at this
    linarith
  nlinarith

end ErdosSwarm.Erdos5
