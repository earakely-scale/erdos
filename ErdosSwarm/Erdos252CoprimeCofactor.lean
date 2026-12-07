import ErdosSwarm.Erdos252

/-!
# Erdős #252: `σₖ(q)` for a cofactor coprime to `M!`

If `q` is coprime to `M!`, every divisor `d ≠ 1` of `q` exceeds `M`. Writing
`σₖ(q) = ∑_{d ∣ q} (q / d)ᵏ = qᵏ ∑_{d ∣ q} 1 / dᵏ` and bounding the terms with `d > 1`
by the telescoping tail `∑_{d > M} 1 / d² ≤ 1 / M` gives, for `k ≥ 2` and `M ≥ 1`,
`qᵏ ≤ σₖ(q) ≤ (1 + 1 / M) qᵏ`. The bound holds for composite `q`, for `q = 1` and for `q = 0`.

The cofactor `q = n / k + 1` is `1` modulo `M!` whenever `k * M! ∣ n`, so it is coprime to `M!`
and the bound applies to it (`sigma_cofactor_le`).
-/

namespace ErdosSwarm.Erdos252

open scoped Nat ArithmeticFunction.sigma

/-- Telescoping tail: `∑_{d = M + 1}^{N} 1 / d² ≤ 1 / M` for `M ≥ 1`. -/
theorem sum_Icc_inv_sq_le_inv {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ d ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  have key : ∀ N : ℕ, M ≤ N →
      ∑ d ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hMN ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hstep : (1 : ℝ) / ((N : ℝ) + 1) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
        rw [div_sub_div _ _ hN0.ne' (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith
  rcases le_or_gt M N with hMN | hNM
  · have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith [key N hMN]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- A divisor `d ≠ 1` of a number coprime to `M!` exceeds `M`. -/
theorem lt_of_dvd_of_coprime_factorial {q M d : ℕ} (hq : Nat.Coprime q M !) (hd : d ∣ q)
    (hd0 : 0 < d) (hd1 : d ≠ 1) : M < d := by
  by_contra h
  have hdM : d ∣ M ! := Nat.dvd_factorial hd0 (not_lt.mp h)
  exact hd1 (Nat.dvd_one.mp (hq ▸ Nat.dvd_gcd hd hdM))

/-- `qᵏ ≤ σₖ(q)` for `k ≠ 0`: `q` is one of its own divisors. -/
theorem pow_le_sigma {k : ℕ} (hk : k ≠ 0) (q : ℕ) : q ^ k ≤ σ k q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [zero_pow hk]
  rw [ArithmeticFunction.sigma_apply]
  exact Finset.single_le_sum (f := fun d => d ^ k) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self q hq.ne')

/-- **Complementary divisors.** For `k ≥ 2`, `M ≥ 1` and `q` coprime to `M!`,
`qᵏ ≤ σₖ(q) ≤ (1 + 1 / M) qᵏ`. -/
theorem sigma_le_of_coprime_factorial {k M q : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M)
    (hq : Nat.Coprime q M !) :
    (q : ℝ) ^ k ≤ (σ k q : ℝ) ∧ (σ k q : ℝ) ≤ (1 + 1 / (M : ℝ)) * (q : ℝ) ^ k := by
  refine ⟨by exact_mod_cast pow_le_sigma (by omega) q, ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp [zero_pow (by omega : k ≠ 0)]
  have hsig : (σ k q : ℝ) = ∑ d ∈ q.divisors, ((q / d : ℕ) : ℝ) ^ k := by
    rw [ArithmeticFunction.sigma_apply]
    push_cast
    exact (Nat.sum_div_divisors q (fun d : ℕ => (d : ℝ) ^ k)).symm
  have hterm : ∀ d ∈ q.divisors,
      ((q / d : ℕ) : ℝ) ^ k = (q : ℝ) ^ k * (1 / (d : ℝ) ^ k) := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div hdq hd0, div_pow]
    field_simp
  have h1 : (1 : ℕ) ∈ q.divisors := Nat.one_mem_divisors.mpr hq0.ne'
  have hsub : q.divisors.erase 1 ⊆ Finset.Icc (M + 1) q := by
    intro d hd
    obtain ⟨hd1, hd⟩ := Finset.mem_erase.mp hd
    have hdq := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_mem_divisors hd
    exact Finset.mem_Icc.mpr
      ⟨lt_of_dvd_of_coprime_factorial hq hdq hd0 hd1, Nat.divisor_le hd⟩
  have hrest : ∑ d ∈ q.divisors.erase 1, (1 : ℝ) / (d : ℝ) ^ k ≤ 1 / (M : ℝ) := by
    calc ∑ d ∈ q.divisors.erase 1, (1 : ℝ) / (d : ℝ) ^ k
        ≤ ∑ d ∈ q.divisors.erase 1, (1 : ℝ) / (d : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro d hd
          have hd1 : (1 : ℝ) ≤ d := by
            exact_mod_cast Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)
          apply one_div_le_one_div_of_le (by positivity)
          exact pow_le_pow_right₀ hd1 hk
      _ ≤ ∑ d ∈ Finset.Icc (M + 1) q, (1 : ℝ) / (d : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 / (M : ℝ) := sum_Icc_inv_sq_le_inv hM q
  have hsplit : ∑ d ∈ q.divisors, (1 : ℝ) / (d : ℝ) ^ k =
      1 + ∑ d ∈ q.divisors.erase 1, (1 : ℝ) / (d : ℝ) ^ k := by
    rw [← Finset.add_sum_erase _ _ h1]
    simp
  rw [hsig, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsplit, mul_comm]
  gcongr

/-- `n / k + 1` is coprime to `M!` when `k * M! ∣ n` (for `k = 0` the cofactor is `1`). -/
theorem coprime_cofactor_factorial {k M n : ℕ} (h : k * M ! ∣ n) :
    Nat.Coprime (n / k + 1) M ! := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨t, rfl⟩ := h
  rw [mul_assoc, Nat.mul_div_cancel_left _ hk]
  simp

/-- The bound for the last cofactor `q = n / k + 1` of the prime-tuple argument. -/
theorem sigma_cofactor_le {k M n : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M) (h : k * M ! ∣ n) :
    (((n / k + 1 : ℕ) : ℝ)) ^ k ≤ (σ k (n / k + 1) : ℝ) ∧
      (σ k (n / k + 1) : ℝ) ≤ (1 + 1 / (M : ℝ)) * ((n / k + 1 : ℕ) : ℝ) ^ k :=
  sigma_le_of_coprime_factorial hk hM (coprime_cofactor_factorial h)

end ErdosSwarm.Erdos252
