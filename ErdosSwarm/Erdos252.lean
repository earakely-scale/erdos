import Mathlib.Data.Nat.Cast.Field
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

/-- `σ₁(n) ≤ n (n + 1) / 2`: the divisors of `n` lie in `[1, n]`. -/
theorem two_mul_sigma_one_le (n : ℕ) : 2 * σ 1 n ≤ n * (n + 1) := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hsub : n.divisors ⊆ Finset.range (n + 1) := fun d hd =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.divisor_le hd))
  have h1 : ∑ d ∈ n.divisors, d ≤ ∑ d ∈ Finset.range (n + 1), d :=
    Finset.sum_le_sum_of_subset hsub
  have h2 := Finset.sum_range_id_mul_two (n + 1)
  simp only [Nat.add_sub_cancel] at h2
  nlinarith [h1, h2]

/-- `∑_{d ≤ N} 1 / d² ≤ 7 / 4`: `1 + 1/4 + ∑_{d ≥ 3} 1 / (d (d - 1))`. -/
theorem sum_inv_sq_le (N : ℕ) : ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 7 / 4 := by
  have key : ∀ N : ℕ, 2 ≤ N →
      ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 7 / 4 - 1 / (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => norm_num [Finset.sum_Icc_succ_top]
    | succ N hN ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hstep : (1 : ℝ) / ((N : ℝ) + 1) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
        rw [div_sub_div _ _ hN0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith
  rcases N with _ | _ | N
  · norm_num
  · norm_num
  · have := key (N + 2) (by omega)
    have h0 : (0 : ℝ) ≤ 1 / ((N + 2 : ℕ) : ℝ) := by positivity
    linarith

/-- `σ₂(n) ≤ 7 n² / 4`: `σ₂(n) = ∑_{d ∣ n} (n / d)² = n² ∑_{d ∣ n} 1 / d²`. -/
theorem sigma_two_le (n : ℕ) : (σ 2 n : ℝ) ≤ 7 / 4 * (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsig : (σ 2 n : ℝ) = ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) ^ 2 := by
    rw [ArithmeticFunction.sigma_apply]
    push_cast
    exact (Nat.sum_div_divisors n (fun d : ℕ => (d : ℝ) ^ 2)).symm
  have hterm : ∀ d ∈ n.divisors,
      ((n / d : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div hdn hd0]
    field_simp
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  rw [hsig, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  calc (n : ℝ) ^ 2 * ∑ d ∈ n.divisors, (1 : ℝ) / (d : ℝ) ^ 2
      ≤ (n : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
    _ ≤ (n : ℝ) ^ 2 * (7 / 4) := mul_le_mul_of_nonneg_left (sum_inv_sq_le n) (by positivity)
    _ = 7 / 4 * (n : ℝ) ^ 2 := by ring

end ErdosSwarm.Erdos252
