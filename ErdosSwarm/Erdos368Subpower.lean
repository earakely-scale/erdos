import Mathlib
import FormalConjectures.ErdosProblems.«368»

/-!
# Erdős #368: `F(n) ≤ n^δ` infinitely often (Schinzel-style)

`Erdos368.F n` is the largest prime factor of `n(n+1)`. For every `δ > 0` there are infinitely
many `n` with `F(n) ≤ n^δ` (FC `erdos_368.variants.subpower`).

Take `n = 2^M - 1`, so `n + 1 = 2^M`. If an odd prime `p` divides `2^M - 1` and `d` is the order
of `2` mod `p`, then `d ∣ M` and `2` is a root of the cyclotomic polynomial `Φ_d` mod `p`. So
`p ∣ Φ_d(2) ≤ 3^φ(d) ≤ 3^φ(M)` (`prime_le_of_dvd_two_pow_sub_one`). The sum of `1/p` over the
primes diverges, so `φ(m)/m = ∏_{p ∣ m} (1 - 1/p)` is `≤ ε` for a primorial `m`, and for all of its
powers (`exists_totient_pow_le`). With `ε = δ/4` and `M = m^k ≥ 2`, every prime factor of
`n(n+1)` is at most `3^φ(M) ≤ 2^{δ(M-1)} ≤ n^δ`.
-/

namespace ErdosSwarm.Erdos368Subpower

open Polynomial Filter Finset

/-- Every prime factor of `2^M - 1` is at most `3^φ(M)`. -/
theorem prime_le_of_dvd_two_pow_sub_one {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (h : p ∣ 2 ^ M - 1) : p ≤ 3 ^ M.totient := by
  have := Fact.mk hp
  have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have h2M : (2 : ZMod p) ^ M = 1 := by
    have h0 : ((2 ^ M - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [Nat.cast_sub h1] at h0
    push_cast at h0
    exact sub_eq_zero.1 h0
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hM.ne'] at h2M
    exact zero_ne_one h2M
  set d := orderOf (2 : ZMod p) with hd
  have hdM : d ∣ M := orderOf_dvd_of_pow_eq_one h2M
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0, zero_dvd_iff] at hdM; omega)
  have hdp : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h20
  have hp1 := hp.one_lt
  have : NeZero (d : ZMod p) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hpd
    have := Nat.le_of_dvd hd0 hpd
    have := Nat.le_of_dvd (by omega) hdp
    omega⟩
  have hroot : IsRoot (cyclotomic d (ZMod p)) 2 :=
    (isRoot_cyclotomic_iff).2 (IsPrimitiveRoot.orderOf 2)
  have hdvd : (p : ℤ) ∣ (cyclotomic d ℤ).eval 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := hroot
    rw [IsRoot, ← map_cyclotomic d (Int.castRingHom (ZMod p))] at h
    have h' := eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic d ℤ) 2
    push_cast at h'
    rw [h'] at h
    simpa using h
  have hpos : 0 < (cyclotomic d ℤ).eval 2 := cyclotomic_pos' d (by norm_num)
  have hle : (p : ℤ) ≤ (cyclotomic d ℤ).eval 2 := Int.le_of_dvd hpos hdvd
  have hR : (((cyclotomic d ℤ).eval 2 : ℤ) : ℝ) ≤ 3 ^ d.totient := by
    have hb := cyclotomic_eval_le_add_one_pow_totient (q := (2 : ℝ)) (by norm_num) d
    have hc := eval_intCast_map (Int.castRingHom ℝ) (cyclotomic d ℤ) 2
    rw [map_cyclotomic] at hc
    push_cast at hc
    rw [eq_intCast] at hc
    rw [← hc]
    norm_num at hb
    exact hb
  have hφ : d.totient ≤ M.totient :=
    Nat.le_of_dvd (Nat.totient_pos.2 hM) (Nat.totient_dvd_of_dvd hdM)
  have hpR : (p : ℝ) ≤ 3 ^ M.totient := by
    calc (p : ℝ) = ((p : ℤ) : ℝ) := by norm_cast
      _ ≤ (((cyclotomic d ℤ).eval 2 : ℤ) : ℝ) := by exact_mod_cast hle
      _ ≤ 3 ^ d.totient := hR
      _ ≤ 3 ^ M.totient := pow_le_pow_right₀ (by norm_num) hφ
  exact_mod_cast hpR

/-- For every `ε > 0` there is `m ≥ 2` with `φ(m^k) ≤ ε m^k` for all `k ≥ 1`. -/
theorem exists_totient_pow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → (((m ^ k).totient : ℕ) : ℝ) ≤ ε * (m ^ k : ℕ) := by
  set f : ℕ → ℝ := Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => Set.indicator_nonneg (fun _ _ => by positivity) n
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf0).1 not_summable_one_div_on_primes
  obtain ⟨N, hN, hN3⟩ := ((ht.eventually_ge_atTop (1 / ε)).and (eventually_ge_atTop 3)).exists
  set s := (range N).filter Nat.Prime with hs
  have hsP : ∀ p ∈ s, p.Prime := fun p hp => (mem_filter.1 hp).2
  have h2s : 2 ∈ s := mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_two⟩
  set m := ∏ p ∈ s, p with hm
  have hpf : m.primeFactors = s := Nat.primeFactors_prod hsP
  have hm2 : 2 ≤ m := by
    have : 2 ∣ m := dvd_prod_of_mem _ h2s
    have hm0 : 0 < m := prod_pos fun p hp => (hsP p hp).pos
    exact Nat.le_of_dvd hm0 this
  -- the sum of `1/p` over `s`
  have hsum : ∑ i ∈ range N, f i = ∑ p ∈ s, (1 : ℝ) / p := by
    rw [hf, sum_indicator_eq_sum_filter]
    rfl
  set S := ∑ p ∈ s, (1 : ℝ) / p with hS
  have hSε : 1 / ε ≤ S := hsum ▸ hN
  have hS0 : 0 ≤ S := sum_nonneg fun p _ => by positivity
  -- the product `∏ (1 - 1/p)` is at most `exp (-S) ≤ 1/(S+1) ≤ ε`
  have hprod : ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ ε := by
    have h1 : ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ s, Real.exp (-(1 / (p : ℝ))) := by
      apply Finset.prod_le_prod
      · intro p hp
        have := (hsP p hp).one_lt
        have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast this.le)
        linarith
      · intro p _
        have := Real.add_one_le_exp (-(1 / (p : ℝ)))
        rw [one_div] at this ⊢
        linarith
    rw [← Real.exp_sum, sum_neg_distrib, ← hS] at h1
    have h2 : Real.exp (-S) ≤ ε := by
      have he := Real.add_one_le_exp S
      rw [Real.exp_neg]
      have hSpos : 0 < S + 1 := by linarith
      rw [inv_le_comm₀ (Real.exp_pos S) hε]
      have : 1 / ε ≤ S + 1 := by linarith
      rw [one_div] at this
      linarith
    linarith
  refine ⟨m, hm2, fun k hk => ?_⟩
  have hpk : (m ^ k).primeFactors = s := by rw [Nat.primeFactors_pow _ (by omega), hpf]
  have hq := Nat.totient_eq_mul_prod_factors (m ^ k)
  rw [hpk] at hq
  have hr : (((m ^ k).totient : ℕ) : ℝ) = ((m ^ k : ℕ) : ℝ) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hq
    push_cast at this ⊢
    exact this
  rw [hr, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **Erdős #368, `variants.subpower`.** For every `δ > 0`, `F(n) ≤ n^δ` for infinitely many `n`. -/
theorem subpower :
    ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, (Erdos368.F n : ℝ) ≤ (n : ℝ) ^ δ := by
  intro δ hδ
  obtain ⟨m, hm2, hm⟩ := exists_totient_pow_le (ε := δ / 4) (by positivity)
  rw [frequently_atTop]
  intro a
  set M := m ^ (a + 1) with hMdef
  have hMa : a + 1 < M := by
    calc a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
      _ ≤ M := Nat.pow_le_pow_left hm2 _
  have hM2 : 2 ≤ M := by omega
  have hMφ := hm (a + 1) (by omega)
  rw [← hMdef] at hMφ
  have h1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hMlt : M < 2 ^ M := Nat.lt_two_pow_self
  refine ⟨2 ^ M - 1, by omega, ?_⟩
  set n := 2 ^ M - 1 with hn
  have hn1 : n + 1 = 2 ^ M := by omega
  -- every prime factor of `n(n+1)` is at most `3^φ(M)`
  have hall : ∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ≤ 3 ^ M.totient := by
    intro p hp hpd
    rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
    · exact prime_le_of_dvd_two_pow_sub_one hp (by omega) h
    · rw [hn1] at h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)
      subst this
      have : 1 ≤ M.totient := Nat.totient_pos.2 (by omega)
      calc 2 ≤ 3 ^ 1 := by norm_num
        _ ≤ 3 ^ M.totient := Nat.pow_le_pow_right (by norm_num) this
  have hF : Erdos368.F n ≤ 3 ^ M.totient := by
    unfold Erdos368.F
    have hgt : 1 < n * (n + 1) := by
      have : 2 ≤ n := by omega
      nlinarith
    exact hall _ (Nat.prime_maxPrimeFac_of_one_lt _ hgt) Nat.maxPrimeFac_dvd
  -- `3^φ(M) ≤ 2^{2φ(M)} ≤ 2^{δ(M-1)} ≤ n^δ`
  have hφR : (M.totient : ℝ) ≤ δ / 4 * M := by exact_mod_cast hMφ
  have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hexp : ((2 * M.totient : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) * δ := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ M)]
    nlinarith
  have hnR : ((2 : ℝ) ^ (M - 1 : ℕ)) ≤ (n : ℝ) := by
    have : 2 ^ (M - 1) ≤ n := by
      have : 2 ^ M = 2 * 2 ^ (M - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    exact_mod_cast this
  calc (Erdos368.F n : ℝ) ≤ ((3 ^ M.totient : ℕ) : ℝ) := by exact_mod_cast hF
    _ ≤ (2 : ℝ) ^ (2 * M.totient : ℕ) := by
      rw [pow_mul]; push_cast
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (2 : ℝ) ^ (((2 * M.totient : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (((M - 1 : ℕ) : ℝ) * δ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 : ℝ) ^ (M - 1 : ℕ)) ^ δ := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hnR hδ.le

end ErdosSwarm.Erdos368Subpower
