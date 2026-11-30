import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace ErdosSwarm.Erdos252

open scoped Nat ArithmeticFunction.sigma

/-- A rational factorial series has integral scaled tails once the cutoff reaches its denominator. -/
theorem tail_isInt_of_eq_div (a : ℕ → ℕ)
    (ha : Summable fun n => (a n : ℝ) / (n ! : ℝ))
    (p : ℤ) (q : ℕ) (hq : 0 < q)
    (h : ∑' n, (a n : ℝ) / (n ! : ℝ) = p / q) :
    ∀ N ≥ q, ∃ z : ℤ,
      ∑' j, (a (N + 1 + j) : ℝ) * (N ! : ℝ) / ((N + 1 + j) ! : ℝ) = z := by
  intro N hN
  have hquot {m : ℕ} (hm : 0 < m) (hd : m ∣ N !) :
      (N ! : ℝ) = (N ! / m : ℕ) * (m : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  let b (n : ℕ) : ℝ := (a n : ℝ) * (N ! : ℝ) / (n ! : ℝ)
  have hb (n : ℕ) : b n = (N ! : ℝ) * ((a n : ℝ) / (n ! : ℝ)) := by
    dsimp [b]
    rw [mul_comm (a n : ℝ), mul_div_assoc]
  have hs : Summable b := by
    rw [funext hb]
    exact ha.mul_left (N ! : ℝ)
  have htotal : ∑' n, b n = ((p * (N ! / q : ℕ) : ℤ) : ℝ) := by
    rw [tsum_congr hb, tsum_mul_left, h, hquot hq (Nat.dvd_factorial hq hN)]
    simp only [Int.cast_mul, Int.cast_natCast]
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  have hprefix : ∑ n ∈ Finset.range (N + 1), b n =
      ((∑ n ∈ Finset.range (N + 1), a n * (N ! / n !) : ℕ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hf : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
    dsimp [b]
    rw [hquot (Nat.factorial_pos n) (Nat.factorial_dvd_factorial hn')]
    field_simp
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  rw [htotal, hprefix] at hsplit
  refine ⟨p * (N ! / q : ℕ) - (∑ n ∈ Finset.range (N + 1), a n * (N ! / n !) : ℕ), ?_⟩
  rw [Int.cast_sub, Int.cast_natCast]
  rw [← eq_sub_iff_add_eq'] at hsplit
  simpa only [b, Nat.add_comm] using hsplit

/-- `n ^ m / n!` is summable. -/
lemma summable_pow_div_factorial (m : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ m / (n ! : ℝ)) := by
  have h := (Real.summable_pow_div_factorial (Real.exp 1)).mul_left (m ! : ℝ)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  have := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) m
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hm : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hm] at this
  rw [div_le_iff₀ hf]
  calc (n : ℝ) ^ m ≤ Real.exp n * m ! := this
    _ = (m ! : ℝ) * (Real.exp 1 ^ n / n !) * n ! := by
        rw [← Real.exp_nat_mul, mul_one]; field_simp

theorem sigma_le_pow (k n : ℕ) : σ k n ≤ n ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ArithmeticFunction.sigma_apply]
  calc ∑ d ∈ n.divisors, d ^ k ≤ ∑ _d ∈ n.divisors, n ^ k :=
        Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left (Nat.divisor_le hd) k
    _ = n.divisors.card * n ^ k := by simp
    _ ≤ n * n ^ k := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
    _ = n ^ (k + 1) := by ring

theorem summable_sigma_div_factorial (k : ℕ) :
    Summable (fun n : ℕ => (σ k n : ℝ) / (n ! : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_pow_div_factorial (k + 1))
  gcongr
  exact_mod_cast sigma_le_pow k n

end ErdosSwarm.Erdos252
