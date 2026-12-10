import ErdosSwarm.Erdos400Legendre
import FormalConjectures.ErdosProblems.«400»

/-!
# Erdős problem 400: `g_k(n) ≪ log n`

Formal Conjectures defines `g k n` as the largest value of `(a₁ + ⋯ + a_k) - n` over
`a : Fin k → ℕ` with `a₁! ⋯ a_k! ∣ n!`, and states `erdos_400.variants.upper_bound`:
`g_k(n) ≪ log n` for `k ≥ 2`. This module proves it.

* `g_le`: for `n ≥ 1`, `g_k(n) ≤ k (⌊log₂ n⌋ + 1)`. If `∏ aᵢ! ∣ n!` then each `aᵢ! ≤ n!`, so
  `aᵢ ≤ n` and `s₂(aᵢ) ≤ ⌊log₂ n⌋ + 1`; `sum_le_add_digits` gives `∑ aᵢ - n ≤ ∑ s₂(aᵢ)`.
* `upper_bound`: `2^⌊log₂ n⌋ ≤ n` and `log 2 > 1/2` give `⌊log₂ n⌋ ≤ 2 log n`, so
  `g_k(n) ≤ 4k log n` for `n ≥ 2`.
-/

namespace ErdosSwarm.Erdos400

open Nat Filter Asymptotics

/-- The binary digit sum of `m ≤ n` is at most `⌊log₂ n⌋ + 1`. -/
theorem digits_two_sum_le {m n : ℕ} (hm : m ≤ n) :
    (Nat.digits 2 m).sum ≤ Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  have hsum : (Nat.digits 2 m).sum ≤ (Nat.digits 2 m).length • 1 :=
    List.sum_le_card_nsmul _ _ fun d hd => by
      have := Nat.digits_lt_base (by norm_num) hd
      omega
  rw [Nat.length_digits 2 m (by norm_num) hm0.ne', smul_eq_mul, mul_one] at hsum
  have := Nat.log_mono_right (b := 2) hm
  omega

/-- `g_k(n) ≤ k (⌊log₂ n⌋ + 1)` for `n ≥ 1`. -/
theorem g_le {k n : ℕ} (hn : 1 ≤ n) : Erdos400.g k n ≤ k * (Nat.log 2 n + 1) := by
  unfold Erdos400.g
  apply csSup_le'
  rintro x ⟨a, ha, rfl⟩
  have hle : ∀ i, a i ≤ n := fun i => by
    have hdvd : (a i)! ∣ n ! := (Finset.dvd_prod_of_mem (fun j => (a j)!) (Finset.mem_univ i)).trans ha
    have hfac : (a i)! ≤ n ! := Nat.le_of_dvd (factorial_pos n) hdvd
    by_contra hlt
    exact absurd hfac (not_le.2 ((Nat.factorial_lt (by omega)).2 (not_le.1 hlt)))
  have h1 := sum_le_add_digits a ha
  have h2 : ∑ i, (Nat.digits 2 (a i)).sum ≤ Finset.univ.card • (Nat.log 2 n + 1) :=
    Finset.sum_le_card_nsmul _ _ _ fun i _ => digits_two_sum_le (hle i)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- `⌊log₂ n⌋ ≤ 2 log n` for `n ≥ 1`. -/
theorem log_two_le_two_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  have h2 := Real.log_two_gt_d9
  have h0 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith

/-- Erdős #400, `variants.upper_bound`: `g_k(n) ≪ log n`. -/
theorem upper_bound : type_of% @_root_.Erdos400.erdos_400.variants.upper_bound := by
  intro k _
  refine IsBigO.of_bound (4 * k) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hg := g_le (k := k) (by omega : 1 ≤ n)
  have hlog1 : (1 : ℝ) ≤ Nat.log 2 n := by
    exact_mod_cast Nat.log_pos (by norm_num) hn
  have hlog := log_two_le_two_mul_log (by omega : 1 ≤ n)
  have hnn : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn]
  have hgR : (Erdos400.g k n : ℝ) ≤ k * ((Nat.log 2 n : ℝ) + 1) := by exact_mod_cast hg
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

end ErdosSwarm.Erdos400
