import FormalConjectures.ErdosProblems.«252»
import ErdosSwarm.Erdos252Tail
import Mathlib.Analysis.SpecificLimits.Basic

/-! Erdős #252, `k = 2`: the scaled `σ₂` tail lies in `(p + 1, p + 2)`. -/

namespace ErdosSwarm.Erdos252

open scoped Nat ArithmeticFunction.sigma

/-- `4 σ₂(n) ≤ 7 n²` in `ℕ`. -/
lemma four_mul_sigma_two_le (n : ℕ) : 4 * σ 2 n ≤ 7 * n ^ 2 := by
  have h := sigma_two_le n
  have h' : ((4 * σ 2 n : ℕ) : ℝ) ≤ ((7 * n ^ 2 : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast h'

/-- `20 σ₂(p+i+2) (p-1)! 4^i ≤ (p+i+2)!` for `p ≥ 100`. -/
lemma sigma_two_term_nat (p i : ℕ) (h : 100 ≤ p) :
    20 * σ 2 (p + (i + 2)) * (p - 1)! * 4 ^ i ≤ (p + (i + 2))! := by
  set n := p + (i + 2) with hn
  have hfp : (p - 1)! * p = p ! := by
    rw [mul_comm]; exact Nat.mul_factorial_pred (by omega)
  have hs := four_mul_sigma_two_le n
  have hf : p ! * (p + 1) ^ i ≤ (p + i)! := Nat.factorial_mul_pow_le_factorial
  have hfac : n ! = n * ((p + i + 1) * (p + i)!) := by
    rw [hn, show p + (i + 2) = (p + i + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
  have h4 : 4 ^ i ≤ (p + 1) ^ i := Nat.pow_le_pow_left (by omega) i
  have ha : 35 * n ≤ (p + i + 1) * p := by
    rw [hn]; nlinarith
  have key : 4 * (20 * σ 2 n * (p - 1)! * 4 ^ i) ≤ 4 * n ! := by
    calc 4 * (20 * σ 2 n * (p - 1)! * 4 ^ i)
        = 20 * (4 * σ 2 n) * (p - 1)! * 4 ^ i := by ring
      _ ≤ 20 * (7 * n ^ 2) * (p - 1)! * 4 ^ i := by gcongr
      _ = 4 * n * (p - 1)! * (35 * n) * 4 ^ i := by ring
      _ ≤ 4 * n * (p - 1)! * ((p + i + 1) * p) * (p + 1) ^ i := by gcongr
      _ = 4 * n * ((p + i + 1) * (((p - 1)! * p) * (p + 1) ^ i)) := by ring
      _ = 4 * n * ((p + i + 1) * (p ! * (p + 1) ^ i)) := by rw [hfp]
      _ ≤ 4 * n * ((p + i + 1) * (p + i)!) := by gcongr
      _ = 4 * n ! := by rw [hfac]; ring
  omega

/-- For `j ≥ 2`, the `j`-th term of the scaled `σ₂` tail is at most `(1/20) (1/4)^(j-2)`. -/
lemma sigma_two_term_le (p i : ℕ) (h : 100 ≤ p) :
    (σ 2 (p + (i + 2)) : ℝ) * ((p - 1)! : ℝ) / ((p + (i + 2))! : ℝ) ≤ 1 / 20 * (1 / 4) ^ i := by
  have hf : (0 : ℝ) < ((p + (i + 2))! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have key : ((20 * σ 2 (p + (i + 2)) * (p - 1)! * 4 ^ i : ℕ) : ℝ) ≤
      (((p + (i + 2))! : ℕ) : ℝ) := by
    exact_mod_cast sigma_two_term_nat p i h
  push_cast at key
  have hr : 1 / 20 * (1 / 4 : ℝ) ^ i = 1 / (20 * 4 ^ i) := by
    rw [div_pow, one_pow]; field_simp
  rw [hr, div_le_div_iff₀ hf (by positivity)]
  nlinarith [key]

lemma sigma_two_term_nonneg (p j : ℕ) :
    0 ≤ (σ 2 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) := by positivity

/-- The term `j = 0` of the scaled `σ₂` tail is `p + 1/p`. -/
lemma sigma_two_term_zero (p : ℕ) (hp : p.Prime) :
    (σ 2 (p + 0) : ℝ) * ((p - 1)! : ℝ) / ((p + 0)! : ℝ) = p + 1 / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hσ : σ 2 (p + 0) = 1 + p ^ 2 := by
    rw [Nat.add_zero, ArithmeticFunction.sigma_apply, hp.divisors,
      Finset.sum_pair (Nat.Prime.one_lt hp).ne]
    simp
  have hfp : ((p ! : ℕ) : ℝ) = ((p - 1)! : ℝ) * p := by
    rw [← Nat.mul_factorial_pred hp.pos.ne']; push_cast; ring
  have hf : (0 : ℝ) < ((p - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [hσ, show p + 0 = p from rfl, hfp]
  push_cast
  field_simp
  ring

/-- The term `j = 1` of the scaled `σ₂` tail lies in `((p+1)/p, 7(p+1)/(4p)]`. -/
lemma sigma_two_term_one (p : ℕ) (hp : p.Prime) :
    1 + 1 / (p : ℝ) ≤ (σ 2 (p + 1) : ℝ) * ((p - 1)! : ℝ) / ((p + 1)! : ℝ) ∧
    (σ 2 (p + 1) : ℝ) * ((p - 1)! : ℝ) / ((p + 1)! : ℝ) ≤ 7 / 4 * (1 + 1 / (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hfp : (((p + 1)! : ℕ) : ℝ) = ((p - 1)! : ℝ) * p * (p + 1) := by
    rw [Nat.factorial_succ, ← Nat.mul_factorial_pred hp.pos.ne']; push_cast; ring
  have hf : (0 : ℝ) < ((p - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hlo : (p + 1) ^ 2 ≤ σ 2 (p + 1) := by
    rw [ArithmeticFunction.sigma_apply]
    exact Finset.single_le_sum (f := fun d => d ^ 2) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ (by omega))
  have hlo' : ((p : ℝ) + 1) ^ 2 ≤ (σ 2 (p + 1) : ℝ) := by exact_mod_cast hlo
  have hhi := sigma_two_le (p + 1)
  push_cast at hhi
  have he : (σ 2 (p + 1) : ℝ) * ((p - 1)! : ℝ) / ((p + 1)! : ℝ) =
      (σ 2 (p + 1) : ℝ) / (p * (p + 1)) := by
    rw [hfp]; field_simp
  have hpp : (0 : ℝ) < p * (p + 1) := by positivity
  rw [he]
  constructor
  · rw [le_div_iff₀ hpp]
    have : (1 + 1 / (p : ℝ)) * (p * (p + 1)) = (p + 1) ^ 2 := by field_simp
    linarith
  · rw [div_le_iff₀ hpp]
    have : 7 / 4 * (1 + 1 / (p : ℝ)) * (p * (p + 1)) = 7 / 4 * (p + 1) ^ 2 := by
      field_simp
    linarith

/-- The scaled tail `(p-1)! ∑_{n ≥ p} σ₂(n)/n!` lies in `(p + 1, p + 2)` for a prime `p ≥ 100`. -/
theorem tail_sigma_two_mem (p : ℕ) (hp : p.Prime) (h : 100 ≤ p) :
    (p : ℝ) + 1 < ∑' j : ℕ, (σ 2 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) ∧
    ∑' j : ℕ, (σ 2 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) < p + 2 := by
  set f : ℕ → ℝ := fun j => (σ 2 (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) with hfdef
  have hg : Summable fun i : ℕ => 1 / 20 * (1 / 4 : ℝ) ^ i :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs2 : Summable fun i : ℕ => f (i + 2) :=
    Summable.of_nonneg_of_le (fun i => sigma_two_term_nonneg p (i + 2))
      (fun i => sigma_two_term_le p i h) hg
  have hs1 : Summable fun i : ℕ => f (i + 1) := (summable_nat_add_iff 1).mp hs2
  have hs : Summable f := (summable_nat_add_iff 1).mp hs1
  have hsplit : ∑' j, f j = f 0 + (f 1 + ∑' i, f (i + 2)) := by
    rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  have h0 : f 0 = p + 1 / p := sigma_two_term_zero p hp
  obtain ⟨h1lo, h1hi⟩ := sigma_two_term_one p hp
  have hp' : (100 : ℝ) ≤ p := by exact_mod_cast h
  have hp0 : (0 : ℝ) < p := by linarith
  have hinv : 0 < 1 / (p : ℝ) := by positivity
  have hinv' : 1 / (p : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hp'
  have hnn : 0 ≤ ∑' i, f (i + 2) := tsum_nonneg fun i => sigma_two_term_nonneg p (i + 2)
  have hle : ∑' i, f (i + 2) ≤ ∑' i : ℕ, 1 / 20 * (1 / 4 : ℝ) ^ i :=
    hs2.tsum_le_tsum (fun i => sigma_two_term_le p i h) hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  have hf1 : f 1 = (σ 2 (p + 1) : ℝ) * ((p - 1)! : ℝ) / ((p + 1)! : ℝ) := rfl
  rw [hsplit, h0, hf1]
  constructor
  · linarith
  · norm_num at hle; nlinarith

/-- `∑ σ₂(n)/n!` is irrational (Erdős–Kac 1954). -/
theorem k_eq_two : Irrational (∑' n : ℕ, (σ 2 n : ℝ) / (n ! : ℝ)) := by
  refine irrational_of_tail_between (fun n => σ 2 n) (summable_sigma_div_factorial 2) ?_
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 100)
  obtain ⟨h0, h1⟩ := tail_sigma_two_mem p hp (by omega)
  refine ⟨p, by omega, (p : ℤ) + 1, ?_, ?_⟩
  · push_cast; simpa using h0
  · push_cast
    have : (p : ℝ) + 1 + 1 = p + 2 := by ring
    rw [this]; simpa using h1

end ErdosSwarm.Erdos252
