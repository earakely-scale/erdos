import FormalConjectures.ErdosProblems.«252»
import ErdosSwarm.Erdos252Tail
import Mathlib.Analysis.SpecificLimits.Basic

/-! Erdős #252, `k = 1`: the scaled `σ₁` tail lies in `(1, 2)`. -/

namespace ErdosSwarm.Erdos252

open scoped Nat ArithmeticFunction.sigma

/-- Auxiliary: `5 (p + i + 2) 4^i ≤ 6 p (p+1)^i` for `p ≥ 10`. -/
lemma sigma_one_aux (p i : ℕ) (h : 10 ≤ p) :
    5 * (p + i + 2) * 4 ^ i ≤ 6 * p * (p + 1) ^ i := by
  induction i with
  | zero => simp; omega
  | succ i ih =>
    have h1 : 5 * (p + (i + 1) + 2) * 4 ^ (i + 1) ≤ 8 * (5 * (p + i + 2) * 4 ^ i) := by
      rw [pow_succ]
      have : p + (i + 1) + 2 ≤ 2 * (p + i + 2) := by omega
      calc 5 * (p + (i + 1) + 2) * (4 ^ i * 4) = 20 * (p + (i + 1) + 2) * 4 ^ i := by ring
        _ ≤ 20 * (2 * (p + i + 2)) * 4 ^ i := by gcongr
        _ = 8 * (5 * (p + i + 2) * 4 ^ i) := by ring
    calc 5 * (p + (i + 1) + 2) * 4 ^ (i + 1) ≤ 8 * (5 * (p + i + 2) * 4 ^ i) := h1
      _ ≤ 8 * (6 * p * (p + 1) ^ i) := Nat.mul_le_mul_left _ ih
      _ ≤ (p + 1) * (6 * p * (p + 1) ^ i) := Nat.mul_le_mul_right _ (by omega)
      _ = 6 * p * (p + 1) ^ (i + 1) := by ring

/-- `5 σ₁(p+i+1) (p-1)! 4^i ≤ 3 (p+i+1)!` for `p ≥ 10`. -/
lemma sigma_one_term_nat (p i : ℕ) (h : 10 ≤ p) :
    5 * σ 1 (p + (i + 1)) * (p - 1)! * 4 ^ i ≤ 3 * (p + (i + 1))! := by
  have hfp : (p - 1)! * p = p ! := by
    rw [mul_comm]; exact Nat.mul_factorial_pred (by omega)
  have hs := two_mul_sigma_one_le (p + (i + 1))
  have hf : p ! * (p + 1) ^ i ≤ (p + i)! := Nat.factorial_mul_pow_le_factorial
  have hfac : (p + (i + 1))! = (p + (i + 1)) * (p + i)! := by
    rw [show p + (i + 1) = (p + i) + 1 by omega, Nat.factorial_succ]
  have ha := sigma_one_aux p i h
  -- 10 σ (p-1)! 4^i ≤ 5 n (n+1) (p-1)! 4^i ≤ 6 n (p-1)! p (p+1)^i ≤ 6 n (p+i)! = 6 n!
  have key : 2 * (5 * σ 1 (p + (i + 1)) * (p - 1)! * 4 ^ i) ≤ 2 * (3 * (p + (i + 1))!) := by
    calc 2 * (5 * σ 1 (p + (i + 1)) * (p - 1)! * 4 ^ i)
        = 5 * (2 * σ 1 (p + (i + 1))) * (p - 1)! * 4 ^ i := by ring
      _ ≤ 5 * ((p + (i + 1)) * (p + (i + 1) + 1)) * (p - 1)! * 4 ^ i := by gcongr
      _ = (p + (i + 1)) * (p - 1)! * (5 * (p + i + 2) * 4 ^ i) := by ring
      _ ≤ (p + (i + 1)) * (p - 1)! * (6 * p * (p + 1) ^ i) := by gcongr
      _ = 6 * (p + (i + 1)) * (((p - 1)! * p) * (p + 1) ^ i) := by ring
      _ = 6 * (p + (i + 1)) * (p ! * (p + 1) ^ i) := by rw [hfp]
      _ ≤ 6 * (p + (i + 1)) * (p + i)! := by gcongr
      _ = 2 * (3 * (p + (i + 1))!) := by rw [hfac]; ring
  omega

/-- For `j ≥ 1`, the `j`-th term of the scaled `σ₁` tail is at most `(3/5) (1/4)^(j-1)`. -/
lemma sigma_one_term_le (p i : ℕ) (h : 10 ≤ p) :
    (σ 1 (p + (i + 1)) : ℝ) * ((p - 1)! : ℝ) / ((p + (i + 1))! : ℝ) ≤ 3 / 5 * (1 / 4) ^ i := by
  have hf : (0 : ℝ) < ((p + (i + 1))! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h4 : (0 : ℝ) < 4 ^ i := by positivity
  have key : ((5 * σ 1 (p + (i + 1)) * (p - 1)! * 4 ^ i : ℕ) : ℝ) ≤
      ((3 * (p + (i + 1))! : ℕ) : ℝ) := by
    exact_mod_cast sigma_one_term_nat p i h
  push_cast at key
  have hr : 3 / 5 * (1 / 4 : ℝ) ^ i = 3 / (5 * 4 ^ i) := by
    rw [one_div, inv_pow]; field_simp
  rw [hr, div_le_div_iff₀ hf (by positivity)]
  nlinarith [key]

lemma sigma_one_term_nonneg (p j : ℕ) :
    0 ≤ (σ 1 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) := by positivity

/-- The term `j = 0` of the scaled `σ₁` tail is `1 + 1/p`. -/
lemma sigma_one_term_zero (p : ℕ) (hp : p.Prime) :
    (σ 1 (p + 0) : ℝ) * ((p - 1)! : ℝ) / ((p + 0)! : ℝ) = 1 + 1 / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hσ : σ 1 (p + 0) = p + 1 := by
    rw [Nat.add_zero, ArithmeticFunction.sigma_one_apply, hp.divisors,
      Finset.sum_pair (Nat.Prime.one_lt hp).ne, add_comm]
  have hfp : ((p ! : ℕ) : ℝ) = ((p - 1)! : ℝ) * p := by
    rw [← Nat.mul_factorial_pred hp.pos.ne']; push_cast; ring
  have hf : (0 : ℝ) < ((p - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [hσ, show p + 0 = p from rfl, hfp]
  push_cast
  field_simp

/-- The scaled tail `(p-1)! ∑_{n ≥ p} σ₁(n)/n!` lies in `(1, 2)` for a prime `p ≥ 100`. -/
theorem tail_sigma_one_mem (p : ℕ) (hp : p.Prime) (h : 100 ≤ p) :
    1 < ∑' j : ℕ, (σ 1 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) ∧
    ∑' j : ℕ, (σ 1 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) < 2 := by
  set f : ℕ → ℝ := fun j => (σ 1 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) with hfdef
  have hg : Summable fun i : ℕ => 3 / 5 * (1 / 4 : ℝ) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs1 : Summable fun i : ℕ => f (i + 1) :=
    Summable.of_nonneg_of_le (fun i => sigma_one_term_nonneg p (i + 1))
      (fun i => sigma_one_term_le p i (by omega)) hg
  have hs : Summable f := (summable_nat_add_iff 1).mp hs1
  have hsplit : ∑' j, f j = f 0 + ∑' i, f (i + 1) := hs.tsum_eq_zero_add
  have h0 : f 0 = 1 + 1 / p := sigma_one_term_zero p hp
  have hp' : (100 : ℝ) ≤ p := by exact_mod_cast h
  have hp0 : (0 : ℝ) < p := by linarith
  have hinv : 0 < 1 / (p : ℝ) := by positivity
  have hinv' : 1 / (p : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hp'
  have hnn : 0 ≤ ∑' i, f (i + 1) := tsum_nonneg fun i => sigma_one_term_nonneg p (i + 1)
  have hle : ∑' i, f (i + 1) ≤ ∑' i : ℕ, 3 / 5 * (1 / 4 : ℝ) ^ i :=
    hs1.tsum_le_tsum (fun i => sigma_one_term_le p i (by omega)) hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  rw [hsplit, h0]
  constructor
  · linarith
  · norm_num at hle; linarith

/-- `∑ σ₁(n)/n!` is irrational (Erdős–Straus 1974). -/
theorem k_eq_one : Irrational (∑' n : ℕ, (σ 1 n : ℝ) / (n ! : ℝ)) := by
  refine irrational_of_tail_between (fun n => σ 1 n) (summable_sigma_div_factorial 1) ?_
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 100)
  obtain ⟨h0, h1⟩ := tail_sigma_one_mem p hp (by omega)
  refine ⟨p, by omega, 1, ?_, ?_⟩
  · simpa using h0
  · norm_num; simpa using h1

end ErdosSwarm.Erdos252
