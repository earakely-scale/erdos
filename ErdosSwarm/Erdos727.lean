import Mathlib
import FormalConjectures.ErdosProblems.«727»
import ErdosSwarm.Erdos30FactorialPrimeInterval

/-!
# Erdős #727, `variants.k_1`: `((n+1)!)² ∣ (2n)!` for infinitely many `n`

Since `(2n)! = C(2n,n)·n!·n!` and `(n+1)! = (n+1)·n!`, the divisibility is the same as
`(n+1)² ∣ C(2n,n)`.

Take primes `r < q` with `3r + 1 ≤ 2q` and `q < 2r`, and put `n = qr − 1`. By Kummer's theorem
(`padicValNat_choose'`), `p² ∣ C(2n,n)` as soon as adding `n + n` in base `p` carries out of
the lowest two digits, i.e. `p ≤ 2·(n mod p)` and `p² ≤ 2·(n mod p²)`.
* For `p = q`: `n mod q = q − 1`, and `n < q²`, so `n mod q² = n`, and `q² ≤ 2n` since `q < 2r`.
* For `p = r`: `n mod r = r − 1`, and `n = r² + (sr − 1)` with `s = q − r < r`, so
  `n mod r² = sr − 1`, and `r² ≤ 2(sr − 1)` since `2s ≥ r + 1`.

So `q²r² = (n+1)²` divides `C(2n,n)`. The accepted prime interval
`ErdosSwarm.Erdos30.eventually_exists_prime_457_div_500` supplies, for every large prime `r`, a
prime `q ∈ ((457/500)(2r−1), 2r−1]`, which meets both constraints once `r ≥ 5`.
-/

namespace ErdosSwarm.Erdos727

open Filter
open scoped Nat

/-- Kummer: if `n + n` carries out of the two lowest base-`p` digits, then `p² ∣ C(2n,n)`. -/
theorem sq_dvd_choose_of_carries {p n : ℕ} (hp : p.Prime) (h1 : p ≤ n % p + n % p)
    (h2 : p ^ 2 ≤ n % p ^ 2 + n % p ^ 2) : p ^ 2 ∣ (n + n).choose n := by
  have := Fact.mk hp
  have hb : Nat.log p (n + n) < n + n + 3 := (Nat.log_le_self _ _).trans_lt (by omega)
  have hsub : ({1, 2} : Finset ℕ) ⊆
      {i ∈ Finset.Ico 1 (n + n + 3) | p ^ i ≤ n % p ^ i + n % p ^ i} := by
    have hp2 : 2 ≤ p := hp.two_le
    have hn : 1 ≤ n := by
      by_contra h0
      simp only [show n = 0 by omega, Nat.zero_mod] at h1
      omega
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp only [Finset.mem_filter, Finset.mem_Ico, pow_one]
      exact ⟨by omega, h1⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨by omega, h2⟩
  have hv : 2 ≤ padicValNat p ((n + n).choose n) := by
    rw [padicValNat_choose' hb]
    exact (Finset.card_le_card hsub).trans' (by decide)
  exact (padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne').mpr hv

/-- `((n+1)!)² ∣ (2n)!` follows from `(n+1)² ∣ C(2n,n)`. -/
theorem factorial_sq_dvd_of_sq_dvd_choose {n : ℕ} (h : (n + 1) ^ 2 ∣ (n + n).choose n) :
    (n + 1)! ^ 2 ∣ (2 * n)! := by
  have hfac : (2 * n)! = (n + n).choose n * (n ! * n !) := by
    rw [two_mul, ← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n n),
      Nat.add_sub_cancel, mul_assoc]
  rw [hfac, Nat.factorial_succ, mul_pow, sq (n !)]
  exact Nat.mul_dvd_mul h dvd_rfl

/-- The two-prime construction: for primes `r < q` with `3r + 1 ≤ 2q` and `q < 2r`, the number
`n = qr − 1` satisfies `((n+1)!)² ∣ (2n)!`. -/
theorem factorial_sq_dvd_of_primes {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hlo : 3 * r + 1 ≤ 2 * q) (hhi : q < 2 * r) :
    (q * r - 1 + 1)! ^ 2 ∣ (2 * (q * r - 1))! := by
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  obtain ⟨s, rfl⟩ : ∃ s, q = r + s := ⟨q - r, by omega⟩
  have hs : 1 ≤ s := by omega
  -- `n = (r + s) * r - 1`; write it in the two base decompositions.
  set n := (r + s) * r - 1 with hn
  have hn1 : n + 1 = (r + s) * r := by
    have : 1 ≤ (r + s) * r := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  -- base `q = r + s`
  have hq_mod : n % (r + s) = r + s - 1 := by
    have hrepr : n = (r + s - 1) + (r + s) * (r - 1) := by
      zify [show 1 ≤ r + s by omega, show 1 ≤ r by omega,
        show 1 ≤ (r + s) * r from Nat.one_le_iff_ne_zero.mpr (by positivity)] at hn1 ⊢
      linear_combination hn1
    rw [hrepr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hq_mod2 : n % (r + s) ^ 2 = n := by
    apply Nat.mod_eq_of_lt
    have : (r + s) * r < (r + s) ^ 2 + 1 := by nlinarith
    omega
  have hqd : (r + s) ^ 2 ∣ (n + n).choose n := by
    apply sq_dvd_choose_of_carries hq
    · rw [hq_mod]; omega
    · rw [hq_mod2]
      have : (r + s) ^ 2 + 2 ≤ 2 * ((r + s) * r) := by nlinarith
      omega
  -- base `r`
  have hr_mod : n % r = r - 1 := by
    have hrepr : n = (r - 1) + r * (r + s - 1) := by
      zify [show 1 ≤ r + s by omega, show 1 ≤ r by omega,
        show 1 ≤ (r + s) * r from Nat.one_le_iff_ne_zero.mpr (by positivity)] at hn1 ⊢
      linear_combination hn1
    rw [hrepr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hr_mod2 : n % r ^ 2 = s * r - 1 := by
    have hsr : 1 ≤ s * r := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hrepr : n = (s * r - 1) + r ^ 2 * 1 := by
      zify [hsr, show 1 ≤ (r + s) * r from Nat.one_le_iff_ne_zero.mpr (by positivity)] at hn1 ⊢
      linear_combination hn1
    rw [hrepr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have : s * r < r ^ 2 := by nlinarith
    omega
  have hrd : r ^ 2 ∣ (n + n).choose n := by
    apply sq_dvd_choose_of_carries hr
    · rw [hr_mod]; omega
    · rw [hr_mod2]
      have : r ^ 2 + 2 ≤ 2 * (s * r) := by nlinarith
      omega
  have hcop : Nat.Coprime ((r + s) ^ 2) (r ^ 2) := by
    apply Nat.Coprime.pow
    rw [Nat.coprime_primes hq hr]
    omega
  apply factorial_sq_dvd_of_sq_dvd_choose
  rw [hn1, mul_pow]
  exact hcop.mul_dvd_of_dvd_of_dvd hqd hrd

/-- Every large prime `r` has a partner prime `q` with `3r + 1 ≤ 2q` and `q < 2r`. -/
theorem eventually_exists_partner :
    ∀ᶠ r : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ 3 * r + 1 ≤ 2 * q ∧ q < 2 * r := by
  have hx : Tendsto (fun r : ℕ => 2 * (r : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  filter_upwards [hx.eventually ErdosSwarm.Erdos30.eventually_exists_prime_457_div_500,
    eventually_ge_atTop 5] with r ⟨q, hq, hlo, hhi⟩ hr5
  refine ⟨q, hq, ?_, ?_⟩
  · have hr5' : (5 : ℝ) ≤ r := by exact_mod_cast hr5
    have : (3 * r + 1 : ℝ) ≤ 2 * q := by linarith
    exact_mod_cast this
  · have : (q : ℝ) < 2 * r := by linarith
    exact_mod_cast this

/-- Erdős #727, `variants.k_1`: `((n+1)!)² ∣ (2n)!` for infinitely many `n`. -/
theorem erdos_727_k_1 : type_of% @_root_.Erdos727.erdos_727.variants.k_1 := by
  show Set.Infinite {n : ℕ | (n + 1)! ^ 2 ∣ (2 * n)!}
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨R, hR⟩ := eventually_atTop.mp eventually_exists_partner
  obtain ⟨r, hrge, hr⟩ := Nat.exists_infinite_primes (max R (N + 2))
  obtain ⟨q, hq, hlo, hhi⟩ := hR r (le_of_max_le_left hrge)
  refine ⟨q * r - 1, factorial_sq_dvd_of_primes hq hr hlo hhi, ?_⟩
  have hNr : N + 2 ≤ r := le_of_max_le_right hrge
  have : r ≤ q * r := Nat.le_mul_of_pos_left r hq.pos
  omega

end ErdosSwarm.Erdos727
