import FormalConjectures.ErdosProblems.«252»
import ErdosSwarm.Erdos252Tail
import Mathlib.Analysis.SpecificLimits.Basic

namespace ErdosSwarm.Erdos252

open scoped Nat ArithmeticFunction.sigma

/-- `σ₀(p+j) · (p-1)! · p · 2^j ≤ 2 · (p+j)!` for a prime `p`. -/
lemma sigma_zero_term_nat (p j : ℕ) (hp : p.Prime) :
    σ 0 (p + j) * (p - 1)! * p * 2 ^ j ≤ 2 * (p + j)! := by
  have hfp : (p - 1)! * p = p ! := by
    rw [mul_comm]; exact Nat.mul_factorial_pred hp.pos.ne'
  rcases j with _ | i
  · simp only [Nat.add_zero, pow_zero, mul_one]
    rw [ArithmeticFunction.sigma_zero_apply, hp.divisors,
      Finset.card_pair (Nat.Prime.one_lt hp).ne, mul_assoc, hfp]
  · have hs : σ 0 (p + (i + 1)) ≤ p + (i + 1) := by
      rw [ArithmeticFunction.sigma_zero_apply]; exact Nat.card_divisors_le_self _
    have hf : p ! * 2 ^ i ≤ (p + i)! := by
      calc p ! * 2 ^ i ≤ p ! * (p + 1) ^ i :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hp.two_le; omega) i)
        _ ≤ (p + i)! := Nat.factorial_mul_pow_le_factorial
    have hfac : (p + (i + 1))! = (p + (i + 1)) * (p + i)! := by
      rw [show p + (i + 1) = (p + i) + 1 by omega, Nat.factorial_succ]
    calc σ 0 (p + (i + 1)) * (p - 1)! * p * 2 ^ (i + 1)
        = σ 0 (p + (i + 1)) * 2 * (p ! * 2 ^ i) := by rw [← hfp]; ring
      _ ≤ (p + (i + 1)) * 2 * (p + i)! := by gcongr
      _ = 2 * (p + (i + 1))! := by rw [hfac]; ring

/-- Each term of the scaled `σ₀` tail is at most `(2/p) (1/2)^j`. -/
lemma sigma_zero_term_le (p j : ℕ) (hp : p.Prime) :
    (σ 0 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) ≤ 2 / p * (1 / 2) ^ j := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hf : (0 : ℝ) < ((p + j)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have key : ((σ 0 (p + j) * (p - 1)! * p * 2 ^ j : ℕ) : ℝ) ≤ ((2 * (p + j)! : ℕ) : ℝ) := by
    exact_mod_cast sigma_zero_term_nat p j hp
  push_cast at key
  have hr : 2 / (p : ℝ) * (1 / 2) ^ j = 2 / ((p : ℝ) * 2 ^ j) := by
    rw [one_div, inv_pow]; field_simp
  rw [hr, div_le_div_iff₀ hf (by positivity)]
  nlinarith [key]

lemma sigma_zero_term_nonneg (p j : ℕ) :
    0 ≤ (σ 0 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) := by positivity

/-- The scaled tail `(p-1)! ∑_{n ≥ p} σ₀(n)/n!` lies in `(0, 1)` for a prime `p ≥ 100`. -/
theorem tail_sigma_zero_mem (p : ℕ) (hp : p.Prime) (h : 100 ≤ p) :
    0 < ∑' j : ℕ, (σ 0 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) ∧
    ∑' j : ℕ, (σ 0 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) < 1 := by
  have hg : Summable fun j : ℕ => 2 / (p : ℝ) * (1 / 2) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs : Summable fun j : ℕ => (σ 0 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) :=
    Summable.of_nonneg_of_le (sigma_zero_term_nonneg p) (fun j => sigma_zero_term_le p j hp) hg
  constructor
  · refine hs.tsum_pos (sigma_zero_term_nonneg p) 0 ?_
    have : σ 0 (p + 0) = 2 := by
      rw [Nat.add_zero, ArithmeticFunction.sigma_zero_apply, hp.divisors,
        Finset.card_pair (Nat.Prime.one_lt hp).ne]
    rw [this]
    have : (0 : ℝ) < ((p - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have : (0 : ℝ) < ((p + 0)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
    positivity
  · have hle := hs.tsum_le_tsum (fun j => sigma_zero_term_le p j hp) hg
    rw [tsum_mul_left, tsum_geometric_two] at hle
    have hp' : (100 : ℝ) ≤ p := by exact_mod_cast h
    have : 2 / (p : ℝ) * 2 < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
    linarith

/-- `∑ σ₀(n)/n!` is irrational (Erdős–Straus 1971). -/
theorem k_eq_zero : Irrational (∑' n : ℕ, (σ 0 n : ℝ) / (n ! : ℝ)) := by
  refine irrational_of_tail_between (fun n => σ 0 n) (summable_sigma_div_factorial 0) ?_
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 100)
  obtain ⟨h0, h1⟩ := tail_sigma_zero_mem p hp (by omega)
  exact ⟨p, by omega, 0, by simpa using h0, by simpa using h1⟩

end ErdosSwarm.Erdos252
