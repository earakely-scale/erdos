import ErdosSwarm.Erdos252PrescribedFactor
import ErdosSwarm.Erdos252PrescribedTail

/-!
# Integer combinations of the divisor-power factorial series in Erdős #252

Write `S_r = ∑' n, σ_r(n)/n!`, `C(r)` for `sigmaStirlingConstant r`, and `A(d)` for the
shift caused by a factor `d` of the last cofactor; it vanishes at `d = 1` and equals
`σₖ(k)/(kᵏ dᵏ)` at primes `d > k`. Suppose `∑_{r=2}^k c(r) S_r` is rational with
`c(k) ≠ 0`. Then for every large `n` the scaled tails `T_r(n)` satisfy
`∑ c(r) T_r(n) ∈ ℤ`. Along the prime pattern with `(k!)^k ∣ n` every `T_r(n)` with
`r < k` is close to `C(r)` modulo `ℤ`. If moreover `T_k(n)` comes arbitrarily close to
`C(k) + A(d)` modulo `ℤ`, then `∑ c(r) C(r) + c(k) A(d)` is an integer for each such
`d`. Taking `d = 1` and a large prime `d` gives the nonzero integer `c(k) σₖ(k)/(kᵏ dᵏ)`
of absolute value below `1`, a contradiction.
-/

namespace ErdosSwarm.Erdos252

open Finset
open scoped Nat ArithmeticFunction.sigma

/-- `n! · S_r` is an integer plus the scaled tail starting at `n + 1`. -/
theorem factorial_mul_sum_eq_int_add_tail (r n : ℕ) :
    ∃ A : ℤ, (n ! : ℝ) * _root_.Erdos252.erdos_252_sum r =
      A + ∑' j, sigmaTailTerm r (n + 1) j := by
  let b (m : ℕ) : ℝ := (σ r m : ℝ) * (n ! : ℝ) / (m ! : ℝ)
  have hb (m : ℕ) : b m = (n ! : ℝ) * ((σ r m : ℝ) / (m ! : ℝ)) := by
    dsimp [b]
    rw [mul_comm (σ r m : ℝ), mul_div_assoc]
  have hs : Summable b := by
    rw [funext hb]
    exact (summable_sigma_div_factorial r).mul_left _
  have hsplit := hs.sum_add_tsum_nat_add (n + 1)
  have htotal : ∑' m, b m = (n ! : ℝ) * _root_.Erdos252.erdos_252_sum r := by
    rw [tsum_congr hb, tsum_mul_left]
    rfl
  have hprefix : ∑ m ∈ range (n + 1), b m =
      ((∑ m ∈ range (n + 1), σ r m * (n ! / m !) : ℕ) : ℝ) := by
    push_cast
    apply sum_congr rfl
    intro m hm
    have hm' : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
    have hf : (m ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    dsimp [b]
    rw [Nat.cast_div (Nat.factorial_dvd_factorial hm') hf]
    field_simp
  have htail : ∑' j, b (j + (n + 1)) = ∑' j, sigmaTailTerm r (n + 1) j := by
    apply tsum_congr
    intro j
    simp only [b, sigmaTailTerm, Nat.add_sub_cancel, Nat.add_comm j (n + 1)]
  refine ⟨((∑ m ∈ range (n + 1), σ r m * (n ! / m !) : ℕ) : ℤ), ?_⟩
  rw [← htotal, ← hsplit, hprefix, htail, Int.cast_natCast]

/-- **Eventual integrality.** If an integer combination `∑_{r ∈ s} c(r) S_r` over any
finite set of exponents equals a rational `q`, then for every `n ≥ q.den` the same
combination of the scaled tails starting at `n + 1` is an integer. -/
theorem sum_tails_isInt_of_eq_rat (s : Finset ℕ) (c : ℕ → ℤ) {q : ℚ}
    (hq : (q : ℝ) = ∑ r ∈ s, (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) :
    ∀ n ≥ q.den, ∃ Z : ℤ, ∑ r ∈ s, (c r : ℝ) * ∑' j, sigmaTailTerm r (n + 1) j = Z := by
  intro n hn
  choose A hA using fun r => factorial_mul_sum_eq_int_add_tail r n
  have hden : q.den ∣ n ! := Nat.dvd_factorial q.den_pos hn
  refine ⟨q.num * (n ! / q.den : ℕ) - ∑ r ∈ s, c r * A r, ?_⟩
  have hqn : (n ! : ℝ) * (q : ℝ) = (q.num : ℝ) * ((n ! / q.den : ℕ) : ℝ) := by
    rw [Nat.cast_div hden (by exact_mod_cast q.den_pos.ne'), Rat.cast_def]
    field_simp
  have hsum : (n ! : ℝ) * (q : ℝ) =
      ∑ r ∈ s, (c r : ℝ) * (A r + ∑' j, sigmaTailTerm r (n + 1) j) := by
    rw [hq, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← hA r]
    ring
  simp only [mul_add, sum_add_distrib] at hsum
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  linarith

/-- For `r ≥ 2`, along the prime pattern the whole scaled tail of exponent `r` lies
within `B/n` of an integer plus `C(r)`. -/
theorem tail_stirling_approx {r : ℕ} (hr : 2 ≤ r) :
    ∃ B > (0 : ℝ), ∀ n : ℕ, r ^ 2 ≤ n → (r !) ^ r ∣ n →
      (∀ j ∈ Icc 1 r, (n / j + 1).Prime) → ∃ z : ℤ,
        |(∑' j, sigmaTailTerm r (n + 1) j) - z - sigmaStirlingConstant r| ≤ B / n := by
  obtain ⟨B, hB, h⟩ := sigma_tail_prefix_stirling_approx hr
  refine ⟨B + 7 / 4 * 2 ^ r, by positivity, fun n hsq hd hp => ?_⟩
  obtain ⟨z, hlo, hhi⟩ := h n hsq hd hp
  have hrn : r ≤ n + 1 := by nlinarith
  obtain ⟨tlo, thi⟩ := sigma_tail_sub_prefix_bounds hr hrn
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by nlinarith)
  have h1 : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rw [h1] at thi
  have h2 : B / ((n : ℝ) + 1) ≤ B / n := div_le_div_of_nonneg_left hB.le hn (by linarith)
  have h3 : 0 ≤ (B + 7 / 4 * 2 ^ r) / (n : ℝ) := by positivity
  refine ⟨z, abs_le.mpr ⟨by linarith, ?_⟩⟩
  rw [add_div]
  linarith

/-- One bound works for every exponent `2 ≤ r < k` along the `(k - 1)`-prime pattern. -/
theorem lower_tails_stirling_approx {k : ℕ} :
    ∃ B > (0 : ℝ), ∀ n : ℕ, k ^ 2 ≤ n → (k !) ^ k ∣ n →
      (∀ j ∈ Ico 1 k, (n / j + 1).Prime) → ∀ r ∈ Ico 2 k, ∃ z : ℤ,
        |(∑' j, sigmaTailTerm r (n + 1) j) - z - sigmaStirlingConstant r| ≤ B / n := by
  choose! B hB hB' using fun r (hr : 2 ≤ r) => tail_stirling_approx hr
  have hsum : 0 ≤ ∑ r ∈ Ico 2 k, B r := sum_nonneg fun r hr => (hB r (mem_Ico.mp hr).1).le
  refine ⟨∑ r ∈ Ico 2 k, B r + 1, by linarith, fun n hn hd hp r hr => ?_⟩
  obtain ⟨hr2, hrk⟩ := mem_Ico.mp hr
  have hsq : r ^ 2 ≤ n := le_trans (Nat.pow_le_pow_left hrk.le 2) hn
  have hdr : (r !) ^ r ∣ n :=
    (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hrk.le) r).trans
      ((pow_dvd_pow _ hrk.le).trans hd)
  have hpr : ∀ j ∈ Icc 1 r, (n / j + 1).Prime := fun j hj =>
    hp j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩)
  obtain ⟨z, hz⟩ := hB' r hr2 n hsq hdr hpr
  refine ⟨z, hz.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  have := single_le_sum (fun i hi => (hB i (mem_Ico.mp hi).1).le) hr
  linarith

/-- A real number within every `ε > 0` of an integer is an integer. -/
theorem exists_int_eq_of_forall_near {x : ℝ} (h : ∀ ε > (0 : ℝ), ∃ z : ℤ, |x - z| < ε) :
    ∃ z : ℤ, x = z := by
  refine ⟨round x, ?_⟩
  by_contra hne
  obtain ⟨z, hz⟩ := h _ (abs_pos.mpr (sub_ne_zero.mpr hne))
  exact absurd (round_le x z) (not_le.mpr hz)

/-- **Core implication.** Let `A : ℕ → ℝ` vanish at `1` and equal `σₖ(k)/(kᵏ dᵏ)` at
primes `d > k`. Suppose that for every `d ≥ 1` coprime to `k!` the exponent-`k` tail comes
arbitrarily close to an integer plus `C(k) + A(d)` at arbitrarily large `n` with
`(k!)^k ∣ n` and the first `k - 1` cofactors prime. Then every integer combination
`∑_{r=2}^k c(r) S_r` with `c(k) ≠ 0` is irrational. -/
theorem irrational_combination_of_tail_limits {k : ℕ} (hk : 2 ≤ k) (c : ℕ → ℤ)
    (hc : c k ≠ 0) (A : ℕ → ℝ) (hA₁ : A 1 = 0)
    (hAp : ∀ d : ℕ, d.Prime → k < d → A d = (σ k k : ℝ) / ((k : ℝ) ^ k * (d : ℝ) ^ k))
    (hgood : ∀ d ≥ 1, d.Coprime k ! → ∀ ε > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N,
      (k !) ^ k ∣ n ∧ (∀ j ∈ Ico 1 k, (n / j + 1).Prime) ∧ ∃ z : ℤ,
        |(∑' i, sigmaTailTerm k (n + 1) i) - z - sigmaStirlingConstant k - A d| < ε) :
    Irrational (∑ r ∈ Icc 2 k, (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) := by
  rintro ⟨q, hq⟩
  let T (r n : ℕ) : ℝ := ∑' j, sigmaTailTerm r (n + 1) j
  let K (d : ℕ) : ℝ :=
    ∑ r ∈ Icc 2 k, (c r : ℝ) * sigmaStirlingConstant r + c k * A d
  -- Rationality makes the combination of scaled tails integral once `q.den ∣ n!`.
  have hint : ∀ n ≥ q.den, ∃ Z : ℤ, ∑ r ∈ Icc 2 k, (c r : ℝ) * T r n = Z :=
    sum_tails_isInt_of_eq_rat _ c hq
  -- The limiting constant `K d` is an integer for every admissible `d`.
  have hK : ∀ d ≥ 1, d.Coprime k ! → ∃ z : ℤ, K d = z := by
    intro d hd hdc
    apply exists_int_eq_of_forall_near
    intro ε hε
    obtain ⟨B, hB, hlow⟩ := lower_tails_stirling_approx (k := k)
    set W : ℝ := ∑ r ∈ Icc 2 k, |(c r : ℝ)| + 1 with hWdef
    have hW : 0 < W := by positivity
    have hε' : 0 < ε / W := div_pos hε hW
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B / (ε / W))
    obtain ⟨n, hn, hd', hp, zk, hzk⟩ :=
      hgood d hd hdc (ε / W) hε' (max (max q.den (k ^ 2)) N₁)
    have hnN : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn)
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (lt_of_le_of_lt (by positivity) hN₁) hnN
    have hBn : B / n ≤ ε / W := by
      rw [div_le_iff₀ hn0]
      have := (div_lt_iff₀ hε').mp hN₁
      nlinarith
    have happ : ∀ r ∈ Icc 2 k, ∃ z : ℤ,
        |T r n - z - sigmaStirlingConstant r - (if r = k then A d else 0)| ≤
          ε / W := by
      intro r hr
      by_cases hrk : r = k
      · subst hrk
        exact ⟨zk, by simpa using hzk.le⟩
      · obtain ⟨z, hz⟩ := hlow n (le_of_max_le_right (le_of_max_le_left hn)) hd' hp r
          (mem_Ico.mpr ⟨(mem_Icc.mp hr).1, lt_of_le_of_ne (mem_Icc.mp hr).2 hrk⟩)
        exact ⟨z, by simpa [hrk] using hz.trans hBn⟩
    choose! z hz using happ
    obtain ⟨Z, hZ⟩ := hint n (le_of_max_le_left (le_of_max_le_left hn))
    refine ⟨Z - ∑ r ∈ Icc 2 k, c r * z r, ?_⟩
    have hk' : k ∈ Icc 2 k := mem_Icc.mpr ⟨hk, le_rfl⟩
    have hexp : K d - ((Z - ∑ r ∈ Icc 2 k, c r * z r : ℤ) : ℝ) = -∑ r ∈ Icc 2 k, (c r : ℝ) *
        (T r n - z r - sigmaStirlingConstant r - (if r = k then A d else 0)) := by
      simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', if_pos hk', hZ, K]
      push_cast
      ring
    rw [hexp, abs_neg]
    calc
      _ ≤ ∑ r ∈ Icc 2 k, |(c r : ℝ) *
          (T r n - z r - sigmaStirlingConstant r - (if r = k then A d else 0))| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Icc 2 k, |(c r : ℝ)| * (ε / W) := by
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

/-- **Composition.** The prime pattern with a prescribed factor `d` of the last
cofactor (`hpat`) and the limiting exponent-`k` tail `C(k) + A(d)` at such a pattern
(`hlim`) together make every integer combination `∑_{r=2}^k c(r) S_r` with `c(k) ≠ 0`
irrational. -/
theorem irrational_combination_of_pattern_and_limit {k : ℕ} (hk : 2 ≤ k) (c : ℕ → ℤ)
    (hc : c k ≠ 0) (A : ℕ → ℝ) (hA₁ : A 1 = 0)
    (hAp : ∀ d : ℕ, d.Prime → k < d → A d = (σ k k : ℝ) / ((k : ℝ) ^ k * (d : ℝ) ^ k))
    (hpat : ∀ d ≥ 1, d.Coprime k ! → ∀ M N : ℕ, ∃ n ≥ N, (k !) ^ k ∣ n ∧
      (∀ j ∈ Ico 1 k, (n / j + 1).Prime) ∧ ∃ u, n / k + 1 = d * u ∧ u.Coprime (d * M !))
    (hlim : ∀ d ≥ 1, d.Coprime k ! → ∀ ε > (0 : ℝ), ∃ M N : ℕ, 0 < M ∧ 0 < N ∧
      ∀ n u, N ≤ n → (k !) ^ k ∣ n → (∀ j ∈ Ico 1 k, (n / j + 1).Prime) →
        n / k + 1 = d * u → u.Coprime (d * M !) → ∃ z : ℤ,
          |(∑' i, sigmaTailTerm k (n + 1) i) - z - sigmaStirlingConstant k - A d| < ε) :
    Irrational (∑ r ∈ Icc 2 k, (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) := by
  refine irrational_combination_of_tail_limits hk c hc A hA₁ hAp fun d hd hdc ε hε N => ?_
  obtain ⟨M, N₀, -, -, hM⟩ := hlim d hd hdc ε hε
  obtain ⟨n, hn, hdiv, hp, u, hu, huc⟩ := hpat d hd hdc M (max N N₀)
  exact ⟨n, le_of_max_le_left hn, hdiv, hp,
    hM n u (le_of_max_le_right hn) hdiv hp hu huc⟩

/-- **Under prime `(k-1)`-tuples, modulo the limiting tail.** With the verbatim
Formal Conjectures tuple hypothesis on `Fin (k - 1)`, the prescribed-factor pattern
(`stirling_pattern_with_prescribed_factor`) discharges `hpat`. What remains is the
deterministic limit `hlim` of the exponent-`k` tail at such a pattern. -/
theorem irrational_combination_of_pred_prime_tuples_of_limit {k : ℕ} (hk : 2 ≤ k)
    (hp : ∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime})
    (c : ℕ → ℤ) (hc : c k ≠ 0) (A : ℕ → ℝ) (hA₁ : A 1 = 0)
    (hAp : ∀ d : ℕ, d.Prime → k < d → A d = (σ k k : ℝ) / ((k : ℝ) ^ k * (d : ℝ) ^ k))
    (hlim : ∀ d ≥ 1, d.Coprime k ! → ∀ ε > (0 : ℝ), ∃ M N : ℕ, 0 < M ∧ 0 < N ∧
      ∀ n u, N ≤ n → (k !) ^ k ∣ n → (∀ j ∈ Ico 1 k, (n / j + 1).Prime) →
        n / k + 1 = d * u → u.Coprime (d * M !) → ∃ z : ℤ,
          |(∑' i, sigmaTailTerm k (n + 1) i) - z - sigmaStirlingConstant k - A d| < ε) :
    Irrational (∑ r ∈ Icc 2 k, (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) :=
  irrational_combination_of_pattern_and_limit hk c hc A hA₁ hAp
    (fun _ hd hdc M N => stirling_pattern_with_prescribed_factor hk hd hdc hp M N) hlim

/-- **Erdős #252 under prime `(k-1)`-tuples: integer combinations.** Assume the verbatim
Formal Conjectures prime-tuples hypothesis for `k - 1` linear forms. Then for every
`c : ℕ → ℤ` with `c k ≠ 0` the combination `∑_{r=2}^k c(r) S_r` is irrational. The
prescribed-factor pattern (`stirling_pattern_with_prescribed_factor`) and the limiting
tail `C(k) + A(k,d)` (`sigma_tail_near_stirling_add_shift`) feed
`irrational_combination_of_pattern_and_limit`. -/
theorem irrational_combination_of_pred_prime_tuples {k : ℕ} (hk : 2 ≤ k)
    (hp : ∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime})
    (c : ℕ → ℤ) (hc : c k ≠ 0) :
    Irrational (∑ r ∈ Icc 2 k, (c r : ℝ) * _root_.Erdos252.erdos_252_sum r) :=
  irrational_combination_of_pred_prime_tuples_of_limit hk hp c hc (lastCofactorShift k)
    (lastCofactorShift_one k) (fun _ hd _ => lastCofactorShift_prime hd)
    (fun d _ _ _ hε => sigma_tail_near_stirling_add_shift hk d hε)

end ErdosSwarm.Erdos252
