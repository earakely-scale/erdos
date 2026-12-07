import ErdosSwarm.Erdos252Prefix

/-!
# A prime-pair criterion for the cubic divisor series

At a prime `p = 8n + 1` with `q = 4n + 1` also prime, multiplicativity gives
`σ₃(p + 1) = 9(1 + q³)`. The first two scaled terms sum to
`p² + 9n + 27/8 + 17/(8p) + 9/(p(p+1))`. For `p ≥ 73`, the third term lies
between `1` and `11/8`, by the reciprocal-cube estimate for `σ₃(p + 2)`.
The resulting gap from the adjacent integers permits the finite-prefix criterion
to apply whenever such prime pairs occur for arbitrarily large `n`.
-/

namespace ErdosSwarm.Erdos252

open Finset
open scoped Nat ArithmeticFunction.sigma

private theorem sum_inv_cube_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ Icc 1 n, (1 : ℝ) / (d : ℝ) ^ 3 ≤ 31 / 24 := by
  have majorant (d : ℕ) (hd : d ∈ Icc 1 n) :
      1 / (d : ℝ) ^ 3 ≤ 1 / 3 * (1 / (d : ℝ) ^ 2) +
        (if d = 1 then 2 / 3 else 0) + (if d = 2 then 1 / 24 else 0) := by
    by_cases h₁ : d = 1
    · subst d
      norm_num
    by_cases h₂ : d = 2
    · subst d
      norm_num
    have hd' := (mem_Icc.mp hd).1
    have h₃ : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
    simp only [if_neg h₁, if_neg h₂, add_zero]
    rw [pow_succ, mul_comm ((d : ℝ) ^ 2), ← one_div_mul_one_div]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) h₃) (by positivity)
  have h := sum_le_sum majorant
  simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_Icc, le_refl,
    show 1 ≤ n by omega, hn, show 1 ≤ 2 by decide, and_self, if_true] at h
  linarith [sum_inv_sq_le n]

/-- The complementary divisors give the uniform estimate `σ₃(n) ≤ (31/24)n³`. -/
theorem sigma_three_le (n : ℕ) : (σ 3 n : ℝ) ≤ 31 / 24 * (n : ℝ) ^ 3 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  have hsub : n.divisors ⊆ Icc 1 n := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  calc
    (σ 3 n : ℝ) = ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) ^ 3 := by
      rw [ArithmeticFunction.sigma_apply]
      push_cast
      exact (Nat.sum_div_divisors n (fun d : ℕ => (d : ℝ) ^ 3)).symm
    _ = ∑ d ∈ n.divisors, (n : ℝ) ^ 3 * (1 / (d : ℝ) ^ 3) := by
      apply sum_congr rfl
      intro d hd
      have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd₀, div_pow, div_eq_mul_one_div]
    _ ≤ (n : ℝ) ^ 3 * (31 / 24) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_cube_le hn)
    _ = _ := mul_comm _ _

private theorem sigma_three_prime {p : ℕ} (hp : p.Prime) : σ 3 p = 1 + p ^ 3 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, sum_pair hp.one_lt.ne, one_pow]

private theorem cubic_prefix_eq (p : ℕ) (hp : 0 < p) :
    sigmaTailPrefix 3 p =
      (σ 3 p : ℝ) / p + (σ 3 (p + 1) : ℝ) / (p * (p + 1)) +
        (σ 3 (p + 2) : ℝ) / (p * (p + 1) * (p + 2)) := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp
  have hf : (0 : ℝ) < (p - 1)! := by exact_mod_cast Nat.factorial_pos _
  have hfac : (p ! : ℝ) = (p : ℝ) * ((p - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred hp.ne').symm
  simp only [sigmaTailPrefix, sigmaTailTerm, sum_range_succ, sum_range_zero, zero_add, Nat.add_zero]
  rw [Nat.factorial_succ (p + 1), Nat.factorial_succ p]
  push_cast
  rw [hfac]
  field_simp
  ring

private theorem cubic_first_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p + 1 = 2 * q) (hcop : Nat.Coprime 2 q) :
    (σ 3 p : ℝ) / p + (σ 3 (p + 1) : ℝ) / (p * (p + 1)) =
      (p : ℝ) ^ 2 + 9 / 8 * (p + 2) + 17 / (8 * p) + 9 / (p * (p + 1)) := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpq : (p : ℝ) + 1 = 2 * q := by exact_mod_cast h
  have hσ : σ 3 (p + 1) = 9 * (1 + q ^ 3) := by
    rw [h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_three_prime Nat.prime_two, sigma_three_prime hq]
    norm_num
  rw [sigma_three_prime hp, hσ]
  push_cast
  rw [show (q : ℝ) = (p + 1) / 2 by linarith]
  field_simp
  ring

private theorem cubic_third_bounds {p : ℕ} (hp : 73 ≤ p) :
    1 ≤ (σ 3 (p + 2) : ℝ) / (p * (p + 1) * (p + 2)) ∧
    (σ 3 (p + 2) : ℝ) / (p * (p + 1) * (p + 2)) ≤ 11 / 8 := by
  have hp' : (73 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := by linarith
  have hlo : (p + 2) ^ 3 ≤ σ 3 (p + 2) := by
    rw [ArithmeticFunction.sigma_apply]
    exact single_le_sum (f := fun d => d ^ 3) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ (by omega))
  have hlo' : ((p : ℝ) + 2) ^ 3 ≤ (σ 3 (p + 2) : ℝ) := by exact_mod_cast hlo
  have hhi := sigma_three_le (p + 2)
  push_cast at hhi
  have hratio : 31 / 24 * ((p : ℝ) + 2) ^ 2 ≤ 11 / 8 * (p * (p + 1)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') hp₀.le]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (p : ℝ)]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hratio (show 0 ≤ (p : ℝ) + 2 by positivity)]

/-- For a prime pair with `n ≥ 9`, the three-term prefix stays at least `1/8` from
both integers bounding it. -/
theorem cubic_prime_pair_prefix {n : ℕ} (hn : 9 ≤ n) (hq : (4 * n + 1).Prime)
    (hp : (8 * n + 1).Prime) :
    let p := 8 * n + 1
    let m : ℕ := p ^ 2 + 9 * n + 4
    (m : ℝ) + 1 / 8 ≤ sigmaTailPrefix 3 p ∧ sigmaTailPrefix 3 p ≤ (m : ℝ) + 1 - 1 / 8 := by
  let p := 8 * n + 1
  let q := 4 * n + 1
  have hp₇₃ : 73 ≤ p := by dsimp [p]; omega
  have hp' : (73 : ℝ) ≤ p := by exact_mod_cast hp₇₃
  have hp₀ : (0 : ℝ) < p := by linarith
  have hline : (p : ℝ) = 8 * (n : ℝ) + 1 := by simp [p]
  have hcop : Nat.Coprime 2 q := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    dsimp [q]
    omega
  have htwo := cubic_first_two (p := p) (q := q) hp hq (by dsimp [p, q]; omega) hcop
  obtain ⟨hlo, hhi⟩ := cubic_third_bounds hp₇₃
  have herr₁ : 17 / (8 * (p : ℝ)) ≤ 1 / 16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have herr₂ : 9 / ((p : ℝ) * (p + 1)) ≤ 1 / 16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg ((p : ℝ) - 2)]
  let m : ℕ := p ^ 2 + 9 * n + 4
  change (m : ℝ) + 1 / 8 ≤ sigmaTailPrefix 3 p ∧ sigmaTailPrefix 3 p ≤ (m : ℝ) + 1 - 1 / 8
  rw [cubic_prefix_eq p hp.pos, htwo]
  dsimp only [m]
  push_cast
  constructor
  · linarith [show 0 ≤ 17 / (8 * (p : ℝ)) by positivity,
      show 0 ≤ 9 / ((p : ℝ) * (p + 1)) by positivity]
  · linarith

/-- The cubic divisor series is irrational if `4n+1` and `8n+1` are simultaneously
prime for arbitrarily large `n`. -/
theorem k_eq_three_of_prime_pairs
    (hpairs : ∀ N : ℕ, ∃ n ≥ N, (4 * n + 1).Prime ∧ (8 * n + 1).Prime) :
    type_of% @_root_.Erdos252.erdos_252.variants.k_eq_three := by
  apply irrational_of_sigma_prefix_between (k := 3) (by decide) (ε := 1 / 8) (by norm_num)
  intro N
  obtain ⟨n, hn, hq, hp⟩ := hpairs (max N 9)
  have h := cubic_prime_pair_prefix ((le_max_right N 9).trans hn) hq hp
  refine ⟨8 * n + 1, by omega, ((8 * n + 1) ^ 2 + 9 * n + 4 : ℕ), ?_⟩
  simpa only [Int.cast_natCast] using h

/-- The two-form prime-tuples hypothesis from Formal Conjectures supplies arbitrarily
large prime pairs `(4n+1, 8n+1)`. Both forms equal one at zero. -/
theorem prime_pairs_of_prime_tuples
    (ht : ∀ (a : Fin 2 → ℕ+) (b : Fin 2 → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i : Fin 2, (a i * n + b i).Prime}) :
    ∀ N : ℕ, ∃ n ≥ N, (4 * n + 1).Prime ∧ (8 * n + 1).Prime := by
  let a : Fin 2 → ℕ+ := ![4, 8]
  let b : Fin 2 → ℕ := fun _ => 1
  have hinf := ht a b fun p hp => ⟨0, by simpa [b] using hp.not_dvd_one⟩
  intro N
  obtain ⟨n, h, hn⟩ := hinf.exists_gt N
  exact ⟨n, hn.le, h 0, h 1⟩

/-- The two-linear-form prime-tuples hypothesis implies irrationality of the cubic
divisor series. -/
theorem k_eq_three_of_prime_tuples
    (ht : ∀ (a : Fin 2 → ℕ+) (b : Fin 2 → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i : Fin 2, (a i * n + b i).Prime}) :
    type_of% @_root_.Erdos252.erdos_252.variants.k_eq_three :=
  k_eq_three_of_prime_pairs (prime_pairs_of_prime_tuples ht)

end ErdosSwarm.Erdos252
