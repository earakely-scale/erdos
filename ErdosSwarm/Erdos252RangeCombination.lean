import ErdosSwarm.Erdos252Combination
import ErdosSwarm.Erdos252LowTails

/-!
# Integer combinations of the divisor-power series from exponent zero (Erdős #252)

Write `S_r = ∑' n, σ_r(n)/n!`. Under the verbatim Formal Conjectures prime-tuples
hypothesis for `k - 1` linear forms, `Erdos252Combination` shows that every integer
combination `∑_{r=2}^k c(r) S_r` with `c(k) ≠ 0` is irrational. Here the sum runs over
`r ∈ range (k + 1)`, so it also contains `c(0) S₀ + c(1) S₁` with arbitrary signs.

The prime pattern used there makes `n + 1` prime (the cofactor of index `j = 1`). At a
prime cutoff `p = n + 1` the scaled tail of exponent `0` tends to `0` and the one of
exponent `1` tends to `1` (`Erdos252LowTails`: `T₀(p) → 0` and `T₁(p) − σ₁(p)/p → 0`
with `σ₁(p)/p = 1 + 1/p`). Both limits are integers, so the two extra terms change the
limiting constant `∑ c(r) C(r) + c(k) A(d)` only by the integer `c(1)`, the same for
every prescribed factor `d`. Comparing `d = 1` with a large prime `d` gives the same
contradiction as before.
-/

namespace ErdosSwarm.Erdos252

open Filter Finset
open scoped Nat ArithmeticFunction.sigma

/-- At a prime cutoff `n + 1` the scaled tails of exponents `0` and `1` are within `ε` of
an integer (of `0` and of `1`) once `n` is large. -/
theorem low_tails_near_int_of_prime {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (n + 1).Prime → ∀ r ∈ range 2, ∃ z : ℤ,
      |(∑' j, sigmaTailTerm r (n + 1) j) - z| < ε := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp tendsto_sigma_zero_tail ε hε
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp tendsto_sigma_one_tail_sub_first (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₀ (max N₁ N₂), fun n hn hp r hr => ?_⟩
  have hr' : r = 0 ∨ r = 1 := by
    have := mem_range.mp hr
    omega
  rcases hr' with rfl | rfl
  · refine ⟨0, ?_⟩
    have := hN₀ (n + 1) (by omega)
    rwa [Real.dist_eq, sub_zero, ← sub_zero (∑' j, sigmaTailTerm 0 (n + 1) j),
      ← Int.cast_zero] at this
  · refine ⟨1, ?_⟩
    have h1 := hN₁ (n + 1) (by omega)
    rw [Real.dist_eq, sub_zero] at h1
    have hσ : σ 1 (n + 1) = 1 + (n + 1) := by
      rw [ArithmeticFunction.sigma_one_apply, hp.divisors, sum_pair hp.one_lt.ne]
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hfirst : (σ 1 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 + 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [hσ]
      push_cast
      field_simp
      ring
    have hsmall : 1 / ((n + 1 : ℕ) : ℝ) < ε / 2 := by
      have hN : (2 / ε : ℝ) < ((n + 1 : ℕ) : ℝ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast (show N₂ ≤ n + 1 by omega))
      rw [div_lt_iff₀ hpos]
      rw [div_lt_iff₀ hε] at hN
      linarith
    have hnn : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    rw [hfirst] at h1
    push_cast at h1 ⊢
    calc
      _ = |((∑' j, sigmaTailTerm 1 (n + 1) j) - (1 + 1 / ((n : ℝ) + 1))) +
          1 / ((n : ℝ) + 1)| := by ring_nf
      _ ≤ |(∑' j, sigmaTailTerm 1 (n + 1) j) - (1 + 1 / ((n : ℝ) + 1))| +
          |1 / ((n : ℝ) + 1)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by
        push_cast at hsmall hnn
        rw [abs_of_nonneg hnn]
        linarith
      _ = ε := by ring

/-- **Core implication from exponent zero.** Same hypotheses as
`irrational_combination_of_tail_limits`: `A` vanishes at `1` and equals `σₖ(k)/(kᵏ dᵏ)`
at primes `d > k`, and for every `d ≥ 1` coprime to `k!` the exponent-`k` tail comes
arbitrarily close to an integer plus `C(k) + A(d)` at arbitrarily large `n` with
`(k!)^k ∣ n` and the first `k - 1` cofactors prime. Then every integer combination
`∑_{r=0}^k c(r) S_r` with `c(k) ≠ 0` is irrational. The cofactor of index `1` makes
`n + 1` prime, where `T₀` and `T₁` are close to the integers `0` and `1`. -/
theorem irrational_range_combination_of_tail_limits {k : ℕ} (hk : 2 ≤ k) (c : ℕ → ℤ)
    (hc : c k ≠ 0) (A : ℕ → ℝ) (hA₁ : A 1 = 0)
    (hAp : ∀ d : ℕ, d.Prime → k < d → A d = (σ k k : ℝ) / ((k : ℝ) ^ k * (d : ℝ) ^ k))
    (hgood : ∀ d ≥ 1, d.Coprime k ! → ∀ ε > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N,
      (k !) ^ k ∣ n ∧ (∀ j ∈ Ico 1 k, (n / j + 1).Prime) ∧ ∃ z : ℤ,
        |(∑' i, sigmaTailTerm k (n + 1) i) - z - sigmaStirlingConstant k - A d| < ε) :
    Irrational (∑ r ∈ range (k + 1), (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) := by
  rintro ⟨q, hq⟩
  let T (r n : ℕ) : ℝ := ∑' j, sigmaTailTerm r (n + 1) j
  -- The limiting constant modulo `ℤ` of exponent `r`: `0` for `r < 2`, else `C(r)`.
  let C (r : ℕ) : ℝ := if r < 2 then 0 else (sigmaStirlingConstant r : ℝ)
  let K (d : ℕ) : ℝ := ∑ r ∈ range (k + 1), (c r : ℝ) * C r + c k * A d
  -- Rationality makes the combination of scaled tails integral once `q.den ∣ n!`.
  have hint : ∀ n ≥ q.den, ∃ Z : ℤ, ∑ r ∈ range (k + 1), (c r : ℝ) * T r n = Z :=
    sum_tails_isInt_of_eq_rat _ c hq
  -- The limiting constant `K d` is an integer for every admissible `d`.
  have hK : ∀ d ≥ 1, d.Coprime k ! → ∃ z : ℤ, K d = z := by
    intro d hd hdc
    apply exists_int_eq_of_forall_near
    intro ε hε
    obtain ⟨B, hB, hlow⟩ := lower_tails_stirling_approx (k := k)
    set W : ℝ := ∑ r ∈ range (k + 1), |(c r : ℝ)| + 1 with hWdef
    have hW : 0 < W := by positivity
    have hε' : 0 < ε / W := div_pos hε hW
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B / (ε / W))
    obtain ⟨N₂, hN₂⟩ := low_tails_near_int_of_prime hε'
    obtain ⟨n, hn, hd', hp, zk, hzk⟩ :=
      hgood d hd hdc (ε / W) hε' (max (max q.den (k ^ 2)) (max N₁ N₂))
    have hnN : (N₁ : ℝ) ≤ n := by exact_mod_cast (show N₁ ≤ n by omega)
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (lt_of_le_of_lt (by positivity) hN₁) hnN
    have hBn : B / n ≤ ε / W := by
      rw [div_le_iff₀ hn0]
      have := (div_lt_iff₀ hε').mp hN₁
      nlinarith
    have hp1 : (n + 1).Prime := by
      simpa using hp 1 (mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have happ : ∀ r ∈ range (k + 1), ∃ z : ℤ,
        |T r n - z - C r - (if r = k then A d else 0)| ≤ ε / W := by
      intro r hr
      have hrk' : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
      by_cases hrk : r = k
      · subst hrk
        have hC : C r = (sigmaStirlingConstant r : ℝ) := if_neg (by omega)
        refine ⟨zk, ?_⟩
        rw [if_pos rfl, hC]
        exact hzk.le
      · by_cases hr2 : r < 2
        · obtain ⟨z, hz⟩ := hN₂ n (by omega) hp1 r (mem_range.mpr hr2)
          have hC : C r = 0 := if_pos hr2
          refine ⟨z, ?_⟩
          rw [if_neg hrk, hC, sub_zero, sub_zero]
          exact hz.le
        · obtain ⟨z, hz⟩ := hlow n (by omega) hd' hp r
            (mem_Ico.mpr ⟨by omega, by omega⟩)
          have hC : C r = (sigmaStirlingConstant r : ℝ) := if_neg hr2
          refine ⟨z, ?_⟩
          rw [if_neg hrk, hC, sub_zero]
          exact hz.trans hBn
    choose! z hz using happ
    obtain ⟨Z, hZ⟩ := hint n (by omega)
    refine ⟨Z - ∑ r ∈ range (k + 1), c r * z r, ?_⟩
    have hk' : k ∈ range (k + 1) := mem_range.mpr (Nat.lt_succ_self k)
    have hexp : K d - ((Z - ∑ r ∈ range (k + 1), c r * z r : ℤ) : ℝ) =
        -∑ r ∈ range (k + 1), (c r : ℝ) *
          (T r n - z r - C r - (if r = k then A d else 0)) := by
      simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', if_pos hk', hZ, K]
      push_cast
      ring
    rw [hexp, abs_neg]
    calc
      _ ≤ ∑ r ∈ range (k + 1), |(c r : ℝ) *
          (T r n - z r - C r - (if r = k then A d else 0))| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ range (k + 1), |(c r : ℝ)| * (ε / W) := by
        refine sum_le_sum fun r hr => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz r hr) (abs_nonneg _)
      _ < W * (ε / W) := by
        rw [← sum_mul, hWdef]
        exact mul_lt_mul_of_pos_right (by linarith) hε'
      _ = ε := by field_simp
  -- Compare `d = 1` with a large prime `d`.
  obtain ⟨z₁, hz₁⟩ := hK 1 le_rfl (Nat.coprime_one_left _)
  obtain ⟨d, hdlt, hdp⟩ := Nat.exists_infinite_primes (max k ((c k).natAbs * σ k k) + 1)
  have hdk : k < d := by omega
  have hdc : d.Coprime k ! :=
    (Nat.Prime.coprime_iff_not_dvd hdp).mpr (by rw [hdp.dvd_factorial]; omega)
  obtain ⟨z₂, hz₂⟩ := hK d hdp.one_lt.le hdc
  have hk0 : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  have hd0 : (0 : ℝ) < (d : ℝ) ^ k := by have := hdp.pos; positivity
  have hdiff : (c k : ℝ) * (σ k k : ℝ) = ((z₂ - z₁ : ℤ) : ℝ) * ((k : ℝ) ^ k * (d : ℝ) ^ k) := by
    have h2 : K d - K 1 = (c k : ℝ) * ((σ k k : ℝ) / ((k : ℝ) ^ k * (d : ℝ) ^ k)) := by
      simp only [K, hA₁, hAp d hdp hdk]
      ring
    rw [hz₁, hz₂] at h2
    push_cast
    rw [h2]
    field_simp
  have hdiffZ : c k * (σ k k : ℤ) = (z₂ - z₁) * ((k : ℤ) ^ k * (d : ℤ) ^ k) := by
    exact_mod_cast hdiff
  have hσk : 1 ≤ σ k k := by
    rw [ArithmeticFunction.sigma_apply]
    exact le_trans (by simp) (single_le_sum (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr (by omega : k ≠ 0)))
  have habs := congrArg Int.natAbs hdiffZ
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
  have hm : (z₂ - z₁).natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at habs
    exact (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hc) (by omega)) habs
  have hkk : 1 ≤ k ^ k := Nat.one_le_pow _ _ (by omega)
  have hdd : d ≤ d ^ k := Nat.le_self_pow (by omega) d
  have : d ≤ (z₂ - z₁).natAbs * (k ^ k * d ^ k) := by
    calc d ≤ 1 * (1 * d ^ k) := by omega
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hkk)
  omega

/-- **Erdős #252 under prime `(k-1)`-tuples: integer combinations from exponent zero.**
Assume the verbatim Formal Conjectures prime-tuples hypothesis for `k - 1` linear forms.
Then for every `c : ℕ → ℤ` with `c k ≠ 0` the combination `∑_{r=0}^k c(r) S_r` is
irrational. The prescribed-factor pattern (`stirling_pattern_with_prescribed_factor`) and
the limiting tail (`sigma_tail_near_stirling_add_shift`) feed
`irrational_range_combination_of_tail_limits`. -/
theorem irrational_range_combination_of_pred_prime_tuples {k : ℕ} (hk : 2 ≤ k)
    (hp : ∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime})
    (c : ℕ → ℤ) (hc : c k ≠ 0) :
    Irrational (∑ r ∈ range (k + 1), (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) := by
  refine irrational_range_combination_of_tail_limits hk c hc (lastCofactorShift k)
    (lastCofactorShift_one k) (fun _ hd _ => lastCofactorShift_prime hd)
    fun d hd hdc ε hε N => ?_
  obtain ⟨M, N₀, -, -, hM⟩ := sigma_tail_near_stirling_add_shift hk d hε
  obtain ⟨n, hn, hdiv, hpn, u, hu, huc⟩ :=
    stirling_pattern_with_prescribed_factor hk hd hdc hp M (max N N₀)
  exact ⟨n, le_of_max_le_left hn, hdiv, hpn,
    hM n u (le_of_max_le_right hn) hdiv hpn hu huc⟩

end ErdosSwarm.Erdos252
