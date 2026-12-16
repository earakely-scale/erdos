import Mathlib
import FormalConjectures.ErdosProblems.«233»
import ErdosSwarm.Erdos5Lower
import ErdosSwarm.Erdos5Telescope

/-!
# Erdős #233: `N (log N)² ≪ ∑_{n < N} g_n²`

FC `Erdos233.erdos_233.variants.lower_bound` states that `N (log N)² = O(∑_{n < N} g_n²)`, where
`g_n = p_{n+1} − p_n` is the `n`-th prime gap (`p_0 = 2`).

**Argument.** The gaps telescope: `∑_{n < N} g_n = p_N − 2` (`ErdosSwarm.Erdos5.sum_primeGap`).
Cauchy–Schwarz then gives `(p_N − 2)² ≤ N · ∑_{n < N} g_n²` (`sq_sub_two_le`). Chebyshev's upper
bound on `π` gives `c N log N ≤ p_N` eventually (`ErdosSwarm.Erdos5.le_nth_prime`), and
`c N log N ≥ 8` for large `N`, so `p_N − 2 ≥ c N log N / 2`. Hence
`c² N (log N)² / 4 ≤ ∑_{n < N} g_n²`, which is the bound with constant `4 / c²` (`lower_bound`).
-/

namespace ErdosSwarm.Erdos233

open Filter Real Asymptotics Finset

/-- Cauchy–Schwarz for the telescoping gaps: `(p_N − 2)² ≤ N · ∑_{n < N} g_n²`. -/
theorem sq_sub_two_le (N : ℕ) :
    ((Nat.nth Nat.Prime N : ℝ) - 2) ^ 2 ≤ N * ∑ n ∈ range N, ((primeGap n : ℕ) : ℝ) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun n => ((primeGap n : ℕ) : ℝ))
  have h2 : 2 ≤ Nat.nth Nat.Prime N := (Nat.prime_nth_prime N).two_le
  have hsum : ∑ n ∈ range N, ((primeGap n : ℕ) : ℝ) = (Nat.nth Nat.Prime N : ℝ) - 2 := by
    rw [← Nat.cast_sum, ErdosSwarm.Erdos5.sum_primeGap, Nat.cast_sub h2]
    norm_num
  rw [hsum, card_range] at h
  exact h

/-- FC `erdos_233.variants.lower_bound`. -/
theorem lower_bound :
    (fun (N : ℕ) => N * (log N)^2) =O[atTop]
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) := by
  obtain ⟨c, hc, hle⟩ := ErdosSwarm.Erdos5.le_nth_prime
  refine IsBigO.of_bound (4 / c ^ 2) ?_
  filter_upwards [hle, eventually_ge_atTop (⌈8 / c⌉₊ + 3)] with N hN hN3
  set S : ℝ := ∑ n ∈ range N, ((primeGap n : ℕ) : ℝ) ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have hNR : (⌈8 / c⌉₊ : ℝ) + 3 ≤ N := by exact_mod_cast hN3
  have hceil : 8 / c ≤ (⌈8 / c⌉₊ : ℝ) := Nat.le_ceil _
  have hNpos : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg ⌈8 / c⌉₊ : (0 : ℝ) ≤ _)]
  have hlog : 1 ≤ log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ N := by linarith [(Nat.cast_nonneg ⌈8 / c⌉₊ : (0 : ℝ) ≤ _)]
    linarith
  have hcN : 8 ≤ c * N := by
    have : 8 / c * c = 8 := div_mul_cancel₀ 8 hc.ne'
    nlinarith
  have h8 : 8 ≤ c * N * log N := by nlinarith
  have hp : c * N * log N / 2 ≤ (Nat.nth Nat.Prime N : ℝ) - 2 := by linarith
  have hsq : (c * N * log N / 2) ^ 2 ≤ N * S :=
    le_trans (pow_le_pow_left₀ (by positivity) hp 2) (sq_sub_two_le N)
  have h' : (N : ℝ) * (c ^ 2 * (N * log N ^ 2) / 4) ≤ N * S := by
    calc (N : ℝ) * (c ^ 2 * (N * log N ^ 2) / 4) = (c * N * log N / 2) ^ 2 := by ring
      _ ≤ N * S := hsq
  have h'' : c ^ 2 * (N * log N ^ 2) / 4 ≤ S := le_of_mul_le_mul_left h' hNpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hS0,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

end ErdosSwarm.Erdos233
