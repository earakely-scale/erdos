import Mathlib
import FormalConjectures.ErdosProblems.«684»

/-!
# Erdős #684: the small-prime part of `C(n, k)` is `1` for `k ≤ (log n)/8`, infinitely often

FC `Erdos684.erdos_684.lower_bound` states that for arbitrarily large `n > 1`, every `k` with
`k ≤ (log n)/8` has `smallPrimePart n k = ∏_{p ≤ k} p ^ v_p(C(n, k)) = 1`.

**Argument.** If `p` is prime, `p ^ a ∣ n + 1` and `k < p ^ a`, then `p ∤ C(n, k)`
(`not_dvd_choose`). This follows from Lucas's theorem, by induction on `a`: the last base-`p`
digit of `n` is `p - 1`, `C(p - 1, j)` is prime to `p`, and `p ^ (a - 1) ∣ n / p + 1`.

Take `N K = lcm(1, …, K) · (K#)` and `n = N K - 1`. For a prime `p ≤ K`, `p ^ (log_p K + 1)`
divides `N K` and exceeds `K`, so `smallPrimePart n k = 1` for every `k ≤ K`
(`smallPrimePart_eq_one`). By Chebyshev's bounds `ψ K ≤ (log 4 + 4) K` and `θ K ≤ (log 4) K`
(Mathlib), `log (N K) = ψ K + θ K ≤ (2 log 4 + 4) K ≤ 8 K`, so `k ≤ (log n)/8` forces `k ≤ K`
(`log_N_le`). Letting `K → ∞` gives the FC statement (`lower_bound`).
-/

namespace ErdosSwarm.Erdos684

open Filter Real _root_.Erdos684

/-- Lucas: if `p ^ a ∣ n + 1` and `k < p ^ a`, then `p ∤ C(n, k)`. -/
theorem not_dvd_choose {p : ℕ} (hp : p.Prime) :
    ∀ a n k : ℕ, p ^ a ∣ n + 1 → k < p ^ a → ¬ p ∣ n.choose k := by
  have := Fact.mk hp
  intro a
  induction a with
  | zero =>
    intro n k _ hk
    rw [pow_zero, Nat.lt_one_iff] at hk
    subst hk
    rw [Nat.choose_zero_right]
    exact hp.not_dvd_one
  | succ a ih =>
    intro n k hdvd hk h
    have hp1 := hp.one_lt
    have hp0 : 0 < p := hp.pos
    obtain ⟨c, hc⟩ : p ∣ n + 1 := (dvd_pow_self p (Nat.succ_ne_zero a)).trans hdvd
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · simp [h0] at hc
      · omega⟩
    have hn : n = p * d + (p - 1) := by
      rw [mul_add, mul_one] at hc
      generalize p * d = m at hc ⊢
      omega
    have hmod : n % p = p - 1 := by
      rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv : n / p = d := by
      rw [hn, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), add_zero]
    have hda : p ^ a ∣ d + 1 := by
      rw [hc, pow_succ'] at hdvd
      exact (Nat.mul_dvd_mul_iff_left hp0).1 hdvd
    have hka : k / p < p ^ a := by
      rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]
      exact hk
    have hB : ¬ p ∣ (n / p).choose (k / p) := by
      rw [hdiv]
      exact ih d (k / p) hda hka
    have hA : ¬ p ∣ (n % p).choose (k % p) := by
      rw [hmod]
      intro hA
      have hkp : k % p ≤ p - 1 := by have := Nat.mod_lt k hp0; omega
      have hfac : (p - 1).choose (k % p) ∣ (p - 1).factorial :=
        Dvd.intro _ ((mul_assoc _ _ _).symm.trans (Nat.choose_mul_factorial_mul_factorial hkp))
      have := (hp.dvd_factorial).1 (hA.trans hfac)
      omega
    have hL : n.choose k % p = ((n % p).choose (k % p) * (n / p).choose (k / p)) % p :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [Nat.dvd_iff_mod_eq_zero, hL, ← Nat.dvd_iff_mod_eq_zero] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
    · exact hA h1
    · exact hB h1

/-- If every prime `p ≤ k` has a power `p ^ a > k` dividing `n + 1`, the small-prime part of
`C(n, k)` is `1`. -/
theorem smallPrimePart_eq_one {n k : ℕ}
    (h : ∀ p ∈ Nat.primesLE k, ∃ a, p ^ a ∣ n + 1 ∧ k < p ^ a) : smallPrimePart n k = 1 := by
  unfold smallPrimePart
  refine Finset.prod_eq_one fun p hp => ?_
  obtain ⟨a, ha, hk⟩ := h p hp
  have hpp : p.Prime := (Nat.mem_primesLE.1 hp).2
  rw [Nat.factorization_eq_zero_of_not_dvd (not_dvd_choose hpp a n k ha hk), pow_zero]

/-- `N K = lcm(1, …, K) · K#`. -/
def N (K : ℕ) : ℕ := Nat.lcmUpto K * primorial K

theorem N_pos (K : ℕ) : 0 < N K := Nat.mul_pos (Nat.lcmUpto_pos K) (primorial_pos K)

/-- For a prime `p ≤ K`, the power `p ^ (log_p K + 1) > K` divides `N K`. -/
theorem pow_dvd_N {p K : ℕ} (hp : p.Prime) (hpK : p ≤ K) : p ^ (p.log K + 1) ∣ N K := by
  rw [pow_succ]
  refine mul_dvd_mul ?_ ?_
  · unfold Nat.lcmUpto
    exact Finset.dvd_lcm (Finset.mem_Icc.2
      ⟨Nat.one_le_pow _ _ hp.pos, Nat.pow_log_le_self p (by have := hp.pos; omega)⟩)
  · rw [primorial_eq_prod_primesLE]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primesLE.2 ⟨hpK, hp⟩)

/-- For `n = N K - 1` and `k ≤ K`, the small-prime part of `C(n, k)` is `1`. -/
theorem smallPrimePart_N_sub_one {K k : ℕ} (hk : k ≤ K) : smallPrimePart (N K - 1) k = 1 := by
  refine smallPrimePart_eq_one fun p hp => ?_
  obtain ⟨hpk, hpp⟩ := Nat.mem_primesLE.1 hp
  refine ⟨p.log K + 1, ?_, ?_⟩
  · rw [Nat.sub_add_cancel (N_pos K)]
    exact pow_dvd_N hpp (hpk.trans hk)
  · exact hk.trans_lt (Nat.lt_pow_succ_log_self hpp.one_lt K)

/-- Chebyshev: `log (N K) ≤ 8 K`. -/
theorem log_N_le (K : ℕ) : Real.log (N K) ≤ 8 * K := by
  have hpsi : Real.log (Nat.lcmUpto K) ≤ (Real.log 4 + 4) * K := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg K)
  have htheta : Real.log (primorial K) ≤ Real.log 4 * K := by
    have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) K)
    rwa [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at h
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]
    linarith [Real.log_two_lt_d9]
  unfold N
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (Nat.lcmUpto_pos K).ne')
    (by exact_mod_cast (primorial_pos K).ne')]
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

/-- `2 K ≤ N K` for `K ≥ 2`. -/
theorem two_mul_le_N {K : ℕ} (hK : 2 ≤ K) : 2 * K ≤ N K := by
  have h1 : K ≤ Nat.lcmUpto K :=
    Nat.le_of_dvd (Nat.lcmUpto_pos K) (by
      unfold Nat.lcmUpto
      exact Finset.dvd_lcm (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩))
  have h2 : 2 ≤ primorial K := by
    have := primorial_mono hK
    rwa [primorial_two] at this
  unfold N
  nlinarith

/-- **Erdős #684, lower bound** (FC `erdos_684.lower_bound`): for arbitrarily large `n > 1`,
the small-prime part of `C(n, k)` is `1` for every `k ≤ (log n)/8`. -/
theorem lower_bound :
    ∃ᶠ n : ℕ in atTop, 1 < n ∧
      ∀ k : ℕ, (k : ℝ) ≤ log (n : ℝ) / 8 → smallPrimePart n k = 1 := by
  refine Filter.frequently_atTop.2 fun a => ?_
  have hN := two_mul_le_N (K := a + 2) (by omega)
  refine ⟨N (a + 2) - 1, by omega, by omega, fun k hk => ?_⟩
  refine smallPrimePart_N_sub_one ?_
  have hpos : (0 : ℝ) < ((N (a + 2) - 1 : ℕ) : ℝ) := by
    have : 0 < N (a + 2) - 1 := by omega
    exact_mod_cast this
  have hle : ((N (a + 2) - 1 : ℕ) : ℝ) ≤ (N (a + 2) : ℝ) := by
    exact_mod_cast Nat.sub_le _ _
  have h1 := Real.log_le_log hpos hle
  have h2 := log_N_le (a + 2)
  have h3 : (k : ℝ) ≤ ((a + 2 : ℕ) : ℝ) := by linarith
  exact_mod_cast h3

end ErdosSwarm.Erdos684
