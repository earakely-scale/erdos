import Mathlib.NumberTheory.Chebyshev

/-!
# Erdős Problem 5: a lower bound on the `N`-th prime

`le_nth_prime`: Chebyshev's upper bound on `π` gives `c · N · log N ≤ p_N` eventually
(with `c = 1/4`).
-/

open Real Filter

namespace ErdosSwarm.Erdos5

/-- `π (p_N) = N + 1` (with `nth` 0-indexed, `p_0 = 2`). -/
private theorem primeCounting_nth_prime_aux (N : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime N) = N + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ,
    ← Nat.primeCounting', Nat.primeCounting'_nth_eq, if_pos (Nat.prime_nth_prime N)]

/-- The `N`-th prime is at least `c · N · log N` for large `N`. -/
theorem le_nth_prime : ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    c * N * Real.log N ≤ (Nat.nth Nat.Prime N : ℝ) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  have hpi := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have htend : Tendsto (fun N : ℕ => ((Nat.nth Nat.Prime N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  filter_upwards [htend.eventually hpi, eventually_ge_atTop 1] with N hN hN1
  set p := Nat.nth Nat.Prime N with hp_def
  rw [Nat.floor_natCast, primeCounting_nth_prime_aux] at hN
  have hp2 : 2 ≤ p := (Nat.prime_nth_prime N).two_le
  have hs : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have key : ∀ n, n + 2 ≤ Nat.nth Nat.Prime n := by
    intro n
    induction n with
    | zero => simp [Nat.nth_prime_zero_eq_two]
    | succ k ih =>
      have : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) := hs (Nat.lt_succ_self k)
      omega
  have hNp : N < p := by have := key N; omega
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hNpR : (N:ℝ) ≤ p := by exact_mod_cast hNp.le
  have hlogp : 0 < log (p:ℝ) := log_pos (by linarith)
  have hlogN : log (N:ℝ) ≤ log p := log_le_log (by linarith) hNpR
  have hlogN0 : 0 ≤ log (N:ℝ) := log_nonneg hNR
  have hl4 : log (4:ℝ) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    linarith
  push_cast at hN
  rw [le_div_iff₀ hlogp] at hN
  -- `(N + 1) log p ≤ 4 p`
  have h3 : ((N:ℝ) + 1) * log p ≤ 4 * p := by nlinarith
  have : (N:ℝ) * log N ≤ 4 * p := by nlinarith
  linarith
