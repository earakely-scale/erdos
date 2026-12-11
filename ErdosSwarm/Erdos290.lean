import Mathlib
import FormalConjectures.ErdosProblems.«290»

/-!
# Erdős #290: the denominator of a partial harmonic sum can drop

For `a ≥ 1` there is `b > a` such that the reduced denominator of `∑_{a ≤ n ≤ b+1} 1/n` is smaller
than that of `∑_{a ≤ n ≤ b} 1/n` (FC `Erdos290.erdos_290`, van Doorn's construction).

Take `K = 3^a` (so `a ≤ K`) and `b = 2K - 1`. Write `H₁` and `H₂` for the two sums.
* `K` is the only `n ∈ [a, b]` with `3^a ∣ n`, so `v₃(H₁) = -a` (`padicValRat_sum_inv_of_unique`).
* In `H₂ = H₁ + 1/(2K)` the two terms `1/K + 1/(2K) = 3/(2K)` have `v₃ = 1 - a`, and every other
  term has `v₃ ≥ 1 - a`, so `v₃(H₂) ≥ 1 - a`.
* The largest power `2^m ≤ b` satisfies `2^m ≥ K ≥ a`, so it is the unique element of `[a, b]` of
  maximal `2`-adic valuation, and `v₂(H₁) = -m ≤ -1 = v₂(1/(2K))`.
* For a prime `p ≥ 5` the new term `1/(2K)` is a `p`-adic unit.
Hence `v_p(den H₂) ≤ v_p(den H₁)` for every prime, with strict inequality at `3`, so
`den H₂ ∣ den H₁` and `den H₂ ≠ den H₁`.
-/

namespace ErdosSwarm.Erdos290

open Finset

/-- A lower bound on the valuation of a finite sum of positive rationals, allowing the empty sum
when the bound is `≤ 0`. -/
theorem le_padicValRat_sum {p : ℕ} [Fact p.Prime] {S : Finset ℕ} {F : ℕ → ℚ} {c : ℤ}
    (hc0 : c ≤ 0) (hF : ∀ i ∈ S, 0 < F i) (hc : ∀ i ∈ S, c ≤ padicValRat p (F i)) :
    c ≤ padicValRat p (∑ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using hc0
  | insert s S hs ih =>
    rw [Finset.sum_insert hs]
    have h1 := hc s (Finset.mem_insert_self s S)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))
    have hpos : 0 < F s + ∑ i ∈ S, F i :=
      add_pos_of_pos_of_nonneg (hF s (Finset.mem_insert_self s S))
        (Finset.sum_nonneg fun i hi => (hF i (Finset.mem_insert_of_mem hi)).le)
    exact le_trans (le_min h1 h2) (padicValRat.min_le_padicValRat_add hpos.ne')

/-- If `x ∈ S` has strictly larger `p`-adic valuation than every other element of `S` (a set of
positive integers), then `v_p(∑_{n ∈ S} 1/n) = -v_p(x)`. -/
theorem padicValRat_sum_inv_of_unique {p : ℕ} [Fact p.Prime] {S : Finset ℕ} {x : ℕ}
    (hS0 : ∀ n ∈ S, 0 < n) (hx : x ∈ S)
    (hlt : ∀ n ∈ S, n ≠ x → padicValNat p n < padicValNat p x) :
    padicValRat p (∑ n ∈ S, (n : ℚ)⁻¹) = -(padicValNat p x : ℤ) := by
  rw [← Finset.add_sum_erase S _ hx]
  have hx0 : 0 < x := hS0 x hx
  have hxv : padicValRat p ((x : ℚ)⁻¹) = -(padicValNat p x : ℤ) := by
    rw [padicValRat.inv, padicValRat.of_nat]
  by_cases he : (S.erase x).Nonempty
  · have hrest : -(padicValNat p x : ℤ) + 1 ≤ padicValRat p (∑ n ∈ S.erase x, (n : ℚ)⁻¹) := by
      refine le_padicValRat_sum ?_ (fun i hi => ?_) (fun i hi => ?_)
      · have := (padicValNat p x).zero_le
        have : padicValNat p x ≠ 0 := by
          obtain ⟨n, hn⟩ := he
          have := hlt n (Finset.mem_of_mem_erase hn) (Finset.ne_of_mem_erase hn)
          omega
        omega
      · have := hS0 i (Finset.mem_of_mem_erase hi)
        positivity
      · rw [padicValRat.inv, padicValRat.of_nat]
        have := hlt i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
        omega
    have hsum_pos : 0 < ∑ n ∈ S.erase x, (n : ℚ)⁻¹ :=
      Finset.sum_pos (fun i hi => by have := hS0 i (Finset.mem_of_mem_erase hi); positivity) he
    rw [padicValRat.add_eq_of_lt (by positivity) (by positivity) hsum_pos.ne' (by omega), hxv]
  · rw [Finset.not_nonempty_iff_eq_empty.1 he, Finset.sum_empty, add_zero, hxv]

/-- The `p`-adic valuation of the reduced denominator of a rational. -/
theorem padicValNat_den (p : ℕ) [hp : Fact p.Prime] (q : ℚ) :
    (padicValNat p q.den : ℤ) = max 0 (-padicValRat p q) := by
  rw [padicValRat_def]
  by_cases hd : p ∣ q.den
  · have hn : padicValInt p q.num = 0 := by
      apply padicValInt.eq_zero_of_not_dvd
      intro h
      have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.mp h
      have h3 : p ∣ 1 := by
        have := Nat.dvd_gcd h1 hd
        rwa [Nat.Coprime.gcd_eq_one q.reduced] at this
      exact hp.out.one_lt.ne' (Nat.dvd_one.mp h3)
    rw [hn]
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    have : (0 : ℤ) ≤ padicValInt p q.num := by positivity
    omega

/-- Compare reduced denominators prime by prime. -/
theorem den_dvd_of_padicValRat {q₁ q₂ : ℚ}
    (h : ∀ p : ℕ, p.Prime → min 0 (padicValRat p q₁) ≤ padicValRat p q₂) :
    q₂.den ∣ q₁.den := by
  rw [← Nat.factorization_le_iff_dvd q₂.den_ne_zero q₁.den_ne_zero, Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · have := Fact.mk hp
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    have h1 := padicValNat_den p q₁
    have h2 := padicValNat_den p q₂
    have := h p hp
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The interval `[a, 2K - 1]` with `a ≤ K`: an element divisible by `K` is `K` itself. -/
theorem eq_of_dvd_of_mem {a K n : ℕ} (hK : 0 < K) (hn : n ∈ Icc a (2 * K - 1)) (ha : 1 ≤ a)
    (hdvd : K ∣ n) : n = K := by
  rw [Finset.mem_Icc] at hn
  obtain ⟨t, rfl⟩ := hdvd
  rcases t with _ | _ | t
  · omega
  · ring
  · have : K * (t + 1 + 1) = K * t + 2 * K := by ring
    omega

/-- **Erdős #290** (van Doorn): for every `a ≥ 1` some `b > a` has
`harmonicDen a (b + 1) < harmonicDen a b`; one can take `b = 2 * 3^a - 1`. -/
theorem erdos_290 :
    ∀ a : ℕ, 1 ≤ a → ∃ b : ℕ, a < b ∧ Erdos290.harmonicDen a (b + 1) < Erdos290.harmonicDen a b := by
  intro a ha
  set K := 3 ^ a with hKdef
  have haK : a < K := Nat.lt_pow_self (by norm_num)
  have hK3 : 3 ≤ K := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  refine ⟨2 * K - 1, by omega, ?_⟩
  have hb1 : 2 * K - 1 + 1 = 2 * K := by omega
  unfold Erdos290.harmonicDen
  rw [hb1]
  set S := Icc a (2 * K - 1) with hS
  have hS0 : ∀ n ∈ S, 0 < n := fun n hn => by rw [hS, Finset.mem_Icc] at hn; omega
  have hKS : K ∈ S := by rw [hS, Finset.mem_Icc]; omega
  set H₁ : ℚ := ∑ n ∈ S, (n : ℚ)⁻¹ with hH₁
  have hH₁def : harmonicBlock a (2 * K - 1) = H₁ := rfl
  have hH₂def : harmonicBlock a (2 * K) = H₁ + ((2 * K : ℕ) : ℚ)⁻¹ := by
    unfold harmonicBlock
    rw [← hb1, Finset.sum_Icc_succ_top (by omega), hb1]
  rw [hH₁def, hH₂def]
  have hH₁pos : 0 < H₁ := Finset.sum_pos (fun i hi => by have := hS0 i hi; positivity) ⟨K, hKS⟩
  have hnew_pos : (0 : ℚ) < ((2 * K : ℕ) : ℚ)⁻¹ := by positivity
  -- 3-adic valuation of `H₁`
  have hv3K : padicValNat 3 K = a := by
    rw [hKdef]; exact padicValNat.prime_pow a
  have hv3H₁ : padicValRat 3 H₁ = -(a : ℤ) := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [hH₁, padicValRat_sum_inv_of_unique hS0 hKS, hv3K]
    intro n hn hne
    rw [hv3K]
    by_contra hge
    push Not at hge
    have hdvd : K ∣ n := (pow_dvd_pow 3 hge).trans pow_padicValNat_dvd
    exact hne (eq_of_dvd_of_mem (by omega) hn ha hdvd)
  -- 3-adic valuation of `H₂`
  have hv3H₂ : 1 - (a : ℤ) ≤ padicValRat 3 (H₁ + ((2 * K : ℕ) : ℚ)⁻¹) := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hsplit : H₁ + ((2 * K : ℕ) : ℚ)⁻¹ =
        ((K : ℚ)⁻¹ + ((2 * K : ℕ) : ℚ)⁻¹) + ∑ n ∈ S.erase K, (n : ℚ)⁻¹ := by
      rw [hH₁, ← Finset.add_sum_erase S _ hKS]; ring
    have hK' : K = 3 * 3 ^ (a - 1) := by
      rw [hKdef, ← pow_succ']; congr 1; omega
    have hpair : (K : ℚ)⁻¹ + ((2 * K : ℕ) : ℚ)⁻¹ = ((2 * 3 ^ (a - 1) : ℕ) : ℚ)⁻¹ := by
      rw [hK']; push_cast; field_simp; ring
    have hpairv : padicValRat 3 ((K : ℚ)⁻¹ + ((2 * K : ℕ) : ℚ)⁻¹) = 1 - (a : ℤ) := by
      rw [hpair, padicValRat.inv, padicValRat.of_nat,
        padicValNat.mul (by norm_num) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num)]
      omega
    have hrest : 1 - (a : ℤ) ≤ padicValRat 3 (∑ n ∈ S.erase K, (n : ℚ)⁻¹) := by
      refine le_padicValRat_sum (by omega) (fun i hi => ?_) (fun i hi => ?_)
      · have := hS0 i (Finset.mem_of_mem_erase hi)
        positivity
      · rw [padicValRat.inv, padicValRat.of_nat]
        have hle : padicValNat 3 i < a := by
          by_contra hge
          push Not at hge
          have hdvd : K ∣ i := (pow_dvd_pow 3 hge).trans pow_padicValNat_dvd
          exact Finset.ne_of_mem_erase hi
            (eq_of_dvd_of_mem (by omega) (Finset.mem_of_mem_erase hi) ha hdvd)
        omega
    have hpos1 : 0 < (K : ℚ)⁻¹ + ((2 * K : ℕ) : ℚ)⁻¹ := by positivity
    have hpos2 : 0 ≤ ∑ n ∈ S.erase K, (n : ℚ)⁻¹ :=
      Finset.sum_nonneg fun i hi => by positivity
    rw [hsplit]
    exact le_trans (le_min (le_of_eq hpairv.symm) hrest)
      (padicValRat.min_le_padicValRat_add (by positivity))
  -- 2-adic valuation of `H₁`
  set m := Nat.log 2 (2 * K - 1) with hm
  have hm_le : 2 ^ m ≤ 2 * K - 1 := Nat.pow_log_le_self 2 (by omega)
  have hm_lt : 2 * K - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hm_ge : K ≤ 2 ^ m := by rw [pow_succ] at hm_lt; omega
  have hm1 : 1 ≤ m := by
    by_contra h0
    push Not at h0
    interval_cases m
    omega
  have hv2H₁ : padicValRat 2 H₁ = -(m : ℤ) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hmS : 2 ^ m ∈ S := by rw [hS, Finset.mem_Icc]; omega
    rw [hH₁, padicValRat_sum_inv_of_unique hS0 hmS, padicValNat.prime_pow]
    intro n hn hne
    rw [padicValNat.prime_pow]
    by_contra hge
    push Not at hge
    have hdvd : 2 ^ m ∣ n := (pow_dvd_pow 2 hge).trans pow_padicValNat_dvd
    obtain ⟨t, rfl⟩ := hdvd
    rw [hS, Finset.mem_Icc] at hn
    rcases t with _ | _ | t
    · omega
    · exact hne (by ring)
    · have h1 : 2 ^ m * (t + 1 + 1) = 2 ^ m * t + 2 * 2 ^ m := by ring
      have h2 : 2 * K - 1 < 2 ^ m * 2 := by rw [← pow_succ]; exact hm_lt
      omega
  -- compare denominators
  have hdvd : (H₁ + ((2 * K : ℕ) : ℚ)⁻¹).den ∣ H₁.den := by
    apply den_dvd_of_padicValRat
    intro p hp
    have := Fact.mk hp
    by_cases h3 : p = 3
    · subst h3
      rw [hv3H₁]
      omega
    · have hnew : min 0 (padicValRat p H₁) ≤ padicValRat p ((2 * K : ℕ) : ℚ)⁻¹ := by
        rw [padicValRat.inv, padicValRat.of_nat]
        by_cases h2 : p = 2
        · subst h2
          rw [hv2H₁, hKdef, padicValNat.mul (by norm_num) (by positivity),
            padicValNat.self (by norm_num),
            padicValNat.eq_zero_of_not_dvd (fun h => by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).1
                (Nat.prime_two.dvd_of_dvd_pow h)
              omega)]
          omega
        · have : padicValNat p (2 * K) = 0 := by
            apply padicValNat.eq_zero_of_not_dvd
            intro h
            rcases (Nat.Prime.dvd_mul hp).1 h with h | h
            · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
            · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
                (hp.dvd_of_dvd_pow h))
          rw [this]
          omega
      exact le_trans (le_min (min_le_right _ _) hnew)
        (padicValRat.min_le_padicValRat_add (by positivity))
  have hne : (H₁ + ((2 * K : ℕ) : ℚ)⁻¹).den ≠ H₁.den := by
    intro heq
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have e1 := padicValNat_den 3 H₁
    have e2 := padicValNat_den 3 (H₁ + ((2 * K : ℕ) : ℚ)⁻¹)
    rw [heq] at e2
    rw [hv3H₁] at e1
    omega
  exact lt_of_le_of_ne (Nat.le_of_dvd H₁.den_pos hdvd) hne

end ErdosSwarm.Erdos290
