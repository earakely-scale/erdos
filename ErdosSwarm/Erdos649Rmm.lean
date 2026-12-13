import Mathlib
import FormalConjectures.ErdosProblems.«649»

/-!
# Erdős #649, `variants.rmm_2020`: infinitely many odd primes `p` with `P(n)P(n+1) ≠ 2p`

FC `Erdos649.erdos_649.variants.rmm_2020` (RMM 2020, Problem 6) says that infinitely many odd
primes `p` have `P(n) · P(n + 1) ≠ 2p` for every `n`, where `P` is `Nat.maxPrimeFac`.

Argument. If `P(n) P(n + 1) = 2p` then `n ≥ 2` and `{P(n), P(n + 1)} = {2, p}`, so one of
`n, n + 1` is a power `2^k` and the other is `M = 2^k ± 1` with `P(M) = p`.

Fix a prime `ℓ ≥ 7`. Aurifeuille's identity
`(2^ℓ + 1 - 2^((ℓ+1)/2)) (2^ℓ + 1 + 2^((ℓ+1)/2)) = 4^ℓ + 1` splits `4^ℓ + 1` into two coprime
factors `A < B` (their difference is a power of two and both are odd), both larger than `25`.
Since `25 ∤ 4^ℓ + 1` (`4^ℓ ≡ -1 (mod 25)` only for `ℓ ≡ 5 (mod 10)`), each of `A`, `B` has a
prime factor other than `5`. Every prime `r ≠ 5` dividing `4^ℓ + 1` has `ord_r(2) = 4ℓ`:
the order divides `4ℓ` but not `2ℓ` (as `2^(2ℓ) ≡ -1`), and order `4` would force `r ∣ 15`.

So `4^ℓ + 1` has two distinct primes `p < q` with the same order `o = 4ℓ` of `2`. Then
`p ∣ 2^k - 1 ↔ o ∣ k ↔ q ∣ 2^k - 1`, and `p ∣ 2^k + 1 ↔ (o ∣ 2k ∧ o ∤ k) ↔ q ∣ 2^k + 1`.
Hence `P(2^k ± 1) = p` is impossible: `q` would divide `2^k ± 1` too, and `q > p`.
Finally `4ℓ ∣ p - 1`, so these primes are unbounded.
-/

namespace ErdosSwarm.Erdos649Rmm

open Nat

/-- Aurifeuille's identity for `4^(2j+1) + 1`. -/
theorem aurifeuille (j : ℕ) :
    (2 ^ (2 * j + 1) + 1 - 2 ^ (j + 1)) * (2 ^ (2 * j + 1) + 1 + 2 ^ (j + 1)) =
      4 ^ (2 * j + 1) + 1 := by
  have hle : 2 ^ (j + 1) ≤ 2 ^ (2 * j + 1) + 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show j + 1 ≤ 2 * j + 1 by omega)
    omega
  zify [hle]
  have h4 : (4 : ℤ) ^ (2 * j + 1) = (2 ^ (2 * j + 1)) ^ 2 := by
    rw [← pow_mul, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  rw [h4]
  have h2 : ((2 : ℤ) ^ (j + 1)) ^ 2 = 2 * 2 ^ (2 * j + 1) := by ring
  nlinarith [h2]

/-- `25 ∤ 4^ℓ + 1` for a prime `ℓ ≠ 5`. -/
theorem not_twentyfive_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : ℓ ≠ 5) : ¬ 25 ∣ 4 ^ ℓ + 1 := by
  intro h
  have hmod : 4 ^ ℓ % 25 = 4 ^ (ℓ % 10) % 25 := by
    conv_lhs => rw [← Nat.div_add_mod ℓ 10, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h10 : ℓ % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hne : ℓ % 10 ≠ 5 := by
    intro h'
    have : 5 ∣ ℓ := by omega
    exact h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hℓ).1 this).symm
  interval_cases h' : ℓ % 10 <;> omega

/-- In `ZMod r`, `r ∣ m` means `(m : ZMod r) = 0`; the two shapes we use. -/
theorem dvd_two_pow_sub_one_iff {r : ℕ} (k : ℕ) :
    r ∣ 2 ^ k - 1 ↔ (2 : ZMod r) ^ k = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_two_pow), sub_eq_zero]
  push_cast
  rfl

theorem dvd_two_pow_add_one_iff {r : ℕ} (k : ℕ) :
    r ∣ 2 ^ k + 1 ↔ (2 : ZMod r) ^ k = -1 := by
  rw [← ZMod.natCast_eq_zero_iff, eq_neg_iff_add_eq_zero]
  push_cast
  rfl

/-- In `ZMod r` for an odd prime `r`: `x = -1 ↔ x^2 = 1 ∧ x ≠ 1`. -/
theorem eq_neg_one_iff {r : ℕ} [hr : Fact r.Prime] (hr2 : r ≠ 2) (x : ZMod r) :
    x = -1 ↔ x ^ 2 = 1 ∧ x ≠ 1 := by
  have : Fact (2 < r) := ⟨lt_of_le_of_ne hr.out.two_le (Ne.symm hr2)⟩
  constructor
  · rintro rfl
    exact ⟨by ring, ZMod.neg_one_ne_one⟩
  · rintro ⟨h1, h2⟩
    have h1' : x * x = 1 := by rw [← sq]; exact h1
    rcases mul_self_eq_one_iff.1 h1' with h | h
    · exact absurd h h2
    · exact h

/-- Two odd primes with the same order of `2` divide the same numbers `2^k - 1`
and the same numbers `2^k + 1`. -/
theorem dvd_transfer {r s : ℕ} [Fact r.Prime] [Fact s.Prime] (hr2 : r ≠ 2) (hs2 : s ≠ 2)
    (ho : orderOf (2 : ZMod r) = orderOf (2 : ZMod s)) (k : ℕ) :
    (r ∣ 2 ^ k - 1 → s ∣ 2 ^ k - 1) ∧ (r ∣ 2 ^ k + 1 → s ∣ 2 ^ k + 1) := by
  constructor
  · intro h
    rw [dvd_two_pow_sub_one_iff] at h ⊢
    rw [← orderOf_dvd_iff_pow_eq_one] at h ⊢
    rwa [← ho]
  · intro h
    rw [dvd_two_pow_add_one_iff, eq_neg_one_iff hr2] at h
    rw [dvd_two_pow_add_one_iff, eq_neg_one_iff hs2]
    obtain ⟨h1, h2⟩ := h
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ho, orderOf_dvd_iff_pow_eq_one, pow_mul] at h1
    refine ⟨h1, fun h3 => h2 ?_⟩
    rw [← orderOf_dvd_iff_pow_eq_one, ho, orderOf_dvd_iff_pow_eq_one]
    exact h3

/-- Every prime `r ≠ 5` dividing `4^ℓ + 1` (`ℓ` prime) has `ord_r(2) = 4ℓ`. -/
theorem orderOf_two_eq {ℓ r : ℕ} (hℓ : ℓ.Prime) [hr : Fact r.Prime] (hdvd : r ∣ 4 ^ ℓ + 1)
    (hr5 : r ≠ 5) : orderOf (2 : ZMod r) = 4 * ℓ := by
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 4 ^ ℓ := dvd_pow (by norm_num) hℓ.ne_zero
    omega
  have hr3 : r ≠ 3 := by
    rintro rfl
    have : 4 ^ ℓ % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  have hneg : (2 : ZMod r) ^ (2 * ℓ) = -1 := by
    rw [← dvd_two_pow_add_one_iff, pow_mul]
    simpa using hdvd
  have hfour : (2 : ZMod r) ^ (4 * ℓ) = 1 := by
    rw [show 4 * ℓ = 2 * (2 * ℓ) by ring, pow_mul', hneg]
    norm_num
  have hnot : ¬ orderOf (2 : ZMod r) ∣ 2 * ℓ := by
    intro h
    rw [orderOf_dvd_iff_pow_eq_one, hneg] at h
    have : Fact (2 < r) := ⟨lt_of_le_of_ne hr.out.two_le (Ne.symm hr2)⟩
    exact ZMod.neg_one_ne_one h
  have hd : orderOf (2 : ZMod r) ∣ 4 * ℓ := orderOf_dvd_of_pow_eq_one hfour
  obtain ⟨d₁, d₂, hd₁, hd₂, hdeq⟩ := Nat.dvd_mul.1 hd
  have hd₁le : d₁ ≤ 4 := Nat.le_of_dvd (by norm_num) hd₁
  rcases hℓ.eq_one_or_self_of_dvd d₂ hd₂ with rfl | rfl
  · -- the order divides 4, so it is 4 and `r ∣ 15`
    interval_cases d₁
    · norm_num at hd₁
    · exact absurd (by rw [← hdeq]; simp) hnot
    · exact absurd (by rw [← hdeq]; simp) hnot
    · norm_num at hd₁
    · exfalso
      have h4 : (2 : ZMod r) ^ 4 = 1 := by
        have := pow_orderOf_eq_one (2 : ZMod r)
        rwa [← hdeq] at this
      have h15 : r ∣ 3 * 5 := (dvd_two_pow_sub_one_iff 4).2 h4
      rcases (Nat.Prime.dvd_mul hr.out).1 h15 with h | h
      · exact hr3 ((Nat.prime_dvd_prime_iff_eq hr.out (by norm_num)).1 h)
      · exact hr5 ((Nat.prime_dvd_prime_iff_eq hr.out (by norm_num)).1 h)
  · interval_cases d₁
    · norm_num at hd₁
    · exact absurd (by rw [← hdeq]; simp) hnot
    · exact absurd (by rw [← hdeq]) hnot
    · norm_num at hd₁
    · rw [← hdeq]

/-- If `P(n) = 2` then `n` is a power of two. -/
theorem eq_two_pow_of_maxPrimeFac_eq_two {n : ℕ} (hn : n ≠ 0) (h : n.maxPrimeFac = 2) :
    ∃ k, n = 2 ^ k :=
  ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn fun {_d} hd hdn =>
    le_antisymm (h ▸ Nat.le_maxPrimeFac hn hd hdn) hd.two_le⟩

/-- `P(m)` is a prime for `m ≥ 2`. -/
theorem maxPrimeFac_prime {m : ℕ} (hm : 2 ≤ m) : m.maxPrimeFac.Prime :=
  Nat.prime_maxPrimeFac_of_one_lt m (by omega)

/-- The core step: if two odd primes `p < q` have the same order of `2`, then
`P(n) P(n + 1) ≠ 2p` for every `n`. -/
theorem maxPrimeFac_mul_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (hpq : p < q) (ho : orderOf (2 : ZMod p) = orderOf (2 : ZMod q)) (n : ℕ) :
    n.maxPrimeFac * (n + 1).maxPrimeFac ≠ 2 * p := by
  have hp : p.Prime := Fact.out
  intro h
  have hp2le := hp.two_le
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp at h; omega
    · simp [(Nat.prime_two).maxPrimeFac_eq_self] at h; omega
  have ha := maxPrimeFac_prime hn
  have hb := maxPrimeFac_prime (show 2 ≤ n + 1 by omega)
  have h2 : 2 ∣ n.maxPrimeFac * (n + 1).maxPrimeFac := h ▸ dvd_mul_right 2 p
  rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h2a | h2b
  · -- `P(n) = 2`, `P(n + 1) = p`
    have ha2 : n.maxPrimeFac = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two ha).1 h2a).symm
    rw [ha2] at h
    have hbp : (n + 1).maxPrimeFac = p := by omega
    obtain ⟨k, rfl⟩ := eq_two_pow_of_maxPrimeFac_eq_two (by omega) ha2
    have hpd : p ∣ 2 ^ k + 1 := hbp ▸ Nat.maxPrimeFac_dvd
    have hqd : q ∣ 2 ^ k + 1 := ((dvd_transfer hp2 hq2 ho k).2 hpd)
    have := Nat.le_maxPrimeFac (by omega) (Fact.out : q.Prime) hqd
    omega
  · -- `P(n) = p`, `P(n + 1) = 2`
    have hb2 : (n + 1).maxPrimeFac = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hb).1 h2b).symm
    rw [hb2] at h
    have hap : n.maxPrimeFac = p := by omega
    obtain ⟨k, hk⟩ := eq_two_pow_of_maxPrimeFac_eq_two (by omega) hb2
    have hn' : n = 2 ^ k - 1 := by omega
    have hpd : p ∣ 2 ^ k - 1 := hn' ▸ hap ▸ Nat.maxPrimeFac_dvd
    have hqd : q ∣ 2 ^ k - 1 := ((dvd_transfer hp2 hq2 ho k).1 hpd)
    have := Nat.le_maxPrimeFac (by omega) (Fact.out : q.Prime) (hn' ▸ hqd)
    omega

/-- `4^ℓ + 1` is odd. -/
theorem ne_two_of_dvd {ℓ r : ℕ} (hℓ : ℓ ≠ 0) (hdvd : r ∣ 4 ^ ℓ + 1) : r ≠ 2 := by
  rintro rfl
  have : 2 ∣ 4 ^ ℓ := dvd_pow (by norm_num) hℓ
  omega

/-- A divisor `X > 5` of `4^ℓ + 1` (`ℓ` a prime `≠ 5`) has a prime factor other than `5`. -/
theorem exists_prime_ne_five {ℓ X : ℕ} (hℓ : ℓ.Prime) (h5 : ℓ ≠ 5) (hX : X ∣ 4 ^ ℓ + 1)
    (hX5 : 5 < X) : ∃ r, r.Prime ∧ r ∣ X ∧ r ≠ 5 := by
  by_contra hcon
  push Not at hcon
  have hX0 : X ≠ 0 := by omega
  obtain ⟨e, he⟩ : ∃ e, X = 5 ^ e :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hX0 fun {_d} hd hdX => hcon _ hd hdX⟩
  have he2 : 2 ≤ e := by
    by_contra h
    interval_cases e <;> simp at he <;> omega
  have h25 : 25 ∣ X := he ▸ (pow_dvd_pow 5 he2)
  exact not_twentyfive_dvd hℓ h5 (h25.trans hX)

/-- For a prime `ℓ ≥ 7`, `4^ℓ + 1` has two distinct prime factors other than `5`. -/
theorem exists_two_primes {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) :
    ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ p ∣ 4 ^ ℓ + 1 ∧ q ∣ 4 ^ ℓ + 1 ∧ p ≠ 5 ∧ q ≠ 5 := by
  obtain ⟨j, rfl⟩ : ∃ j, ℓ = 2 * j + 1 := (hℓ.odd_of_ne_two (by omega)).exists_bit1.imp
    fun j hj => by omega
  have hj : 3 ≤ j := by omega
  set A := 2 ^ (2 * j + 1) + 1 - 2 ^ (j + 1) with hA
  set B := 2 ^ (2 * j + 1) + 1 + 2 ^ (j + 1) with hB
  have hAB : A * B = 4 ^ (2 * j + 1) + 1 := aurifeuille j
  have hpow : 2 ^ (2 * j + 1) = 2 ^ (j + 1) * 2 ^ j := by rw [← pow_add]; congr 1; omega
  have h8 : 8 ≤ 2 ^ j := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have hj1 : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbig : 8 * 2 ^ (j + 1) ≤ 2 ^ (2 * j + 1) := by rw [hpow]; nlinarith
  have hA5 : 5 < A := by omega
  have hB5 : 5 < B := by omega
  have h5 : 2 * j + 1 ≠ 5 := by
    intro h
    have : j = 2 := by omega
    omega
  obtain ⟨r₁, hr₁, hr₁A, hr₁5⟩ :=
    exists_prime_ne_five hℓ h5 (hAB ▸ dvd_mul_right A B) hA5
  obtain ⟨r₂, hr₂, hr₂B, hr₂5⟩ :=
    exists_prime_ne_five hℓ h5 (hAB ▸ dvd_mul_left B A) hB5
  have hr₁d : r₁ ∣ 4 ^ (2 * j + 1) + 1 := hAB ▸ hr₁A.trans (dvd_mul_right A B)
  have hr₂d : r₂ ∣ 4 ^ (2 * j + 1) + 1 := hAB ▸ hr₂B.trans (dvd_mul_left B A)
  have hne : r₁ ≠ r₂ := by
    rintro rfl
    have hsub : r₁ ∣ B - A := Nat.dvd_sub hr₂B hr₁A
    have hBA : B - A = 2 ^ (j + 2) := by
      rw [pow_succ]; omega
    rw [hBA] at hsub
    have := (Nat.prime_dvd_prime_iff_eq hr₁ Nat.prime_two).1 (hr₁.dvd_of_dvd_pow hsub)
    exact ne_two_of_dvd (by omega) hr₁d this
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨r₁, r₂, hr₁, hr₂, h, hr₁d, hr₂d, hr₁5, hr₂5⟩
  · exact ⟨r₂, r₁, hr₂, hr₁, h, hr₂d, hr₁d, hr₂5, hr₁5⟩

/-- **Erdős #649, `variants.rmm_2020`** (RMM 2020, Problem 6): infinitely many odd primes `p`
have `P(n) P(n + 1) ≠ 2p` for every `n`. -/
theorem rmm_2020 :
    {p : ℕ | p.Prime ∧ Odd p ∧
      ∀ n : ℕ, n.maxPrimeFac * (n + 1).maxPrimeFac ≠ 2 * p}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro a
  obtain ⟨ℓ, hℓa, hℓ⟩ := Nat.exists_infinite_primes (a + 7)
  obtain ⟨p, q, hp, hq, hpq, hpd, hqd, hp5, hq5⟩ := exists_two_primes hℓ (by omega)
  have := Fact.mk hp
  have := Fact.mk hq
  have hop := orderOf_two_eq hℓ hpd hp5
  have hoq := orderOf_two_eq hℓ hqd hq5
  have hp2 := ne_two_of_dvd hℓ.ne_zero hpd
  have hq2 := ne_two_of_dvd hℓ.ne_zero hqd
  refine ⟨p, ⟨hp, hp.odd_of_ne_two hp2, maxPrimeFac_mul_ne hp2 hq2 hpq (hop.trans hoq.symm)⟩, ?_⟩
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h')
    have := hp.two_le
    omega
  have hdvd := ZMod.orderOf_dvd_card_sub_one h20
  rw [hop] at hdvd
  have := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
  omega

end ErdosSwarm.Erdos649Rmm
