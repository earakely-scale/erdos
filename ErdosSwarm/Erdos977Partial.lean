import Mathlib
import FormalConjectures.ErdosProblems.«977»
import ErdosSwarm.Erdos479Bang

/-!
# Erdős #977, `variants.schinzel`: every case except the Aurifeuillian one

Schinzel [Sc62] proved `P(2^n - 1) > 2n` for `n > 12`, where `P` is the greatest prime factor
(FC's `Erdos977.erdos_977.variants.schinzel`). This file proves it for every `n ≥ 3`, `n ≠ 6`
with `n % 8 ≠ 4`. It also reduces the full statement to the case where `n % 8 = 4`, `n + 1` is
prime and `2` is a primitive root modulo `n + 1`:

* `two_mul_lt_of_not_primitiveRoot`: if `n ≥ 2`, `n ≠ 6`, and `n + 1` is not a prime modulo which
  `2` has order `n`, then `2n < P(2^n - 1)`.
* `two_mul_lt_of_mod_four_eq_two`: if `n ≥ 3`, `n ≠ 6` and `n % 4 = 2`, then `2n < P(2^n - 1)`.
* `two_mul_lt_of_mod_eight_ne_four`: if `n ≥ 3`, `n ≠ 6` and `n % 8 ≠ 4`, then `2n < P(2^n - 1)`.
* `schinzel_or_aurifeuillian`: for `n > 12`, either `2n < P(2^n - 1)`, or `n % 8 = 4`, `n + 1` is
  prime and `orderOf (2 : ZMod (n + 1)) = n`.
* `schinzel_of_aurifeuillian`: FC's `erdos_977.variants.schinzel` follows from that last case.

Proof. Bang's theorem (the accepted `ErdosSwarm.Erdos479.exists_prime_orderOf_two_eq`) gives a
prime `p` with `ord_p(2) = n`. Then `p ∣ 2^n - 1` and `p = kn + 1`. If `k ≥ 2` then `p > 2n`.
If `k = 1` then `n + 1` is prime and `2` is a primitive root modulo it:
* if `n + 1 ≡ ±1 (mod 8)`, then `2` is a square modulo `n + 1`, so `2^(n/2) = 1`, contradiction;
* if `n = 2m` with `m` odd, Bang's prime `r` for `m` has `2m ∣ r - 1` (`r` is odd). `r = 2m + 1`
  would have order `n ≠ m`, so `r ≥ 4m + 1 = 2n + 1`, and `r ∣ 2^m - 1 ∣ 2^n - 1`.
The remaining case `n ≡ 4 (mod 8)` (e.g. `n = 12`, where `P(4095) = 13`) needs the Aurifeuillian
factorization `4^m + 1 = (2^m - 2^((m+1)/2) + 1)(2^m + 2^((m+1)/2) + 1)` and is not done here.

Everything here is checked by Lean, on the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos977

open ErdosSwarm.Erdos479

/-- If `2` has order `m ≥ 1` modulo a prime `p`, then `m ∣ p - 1` and `p ∣ 2^m - 1`. -/
theorem dvd_of_orderOf_two {m p : ℕ} (hp : p.Prime) (hord : orderOf (2 : ZMod p) = m)
    (hm : 1 ≤ m) : m ∣ p - 1 ∧ p ∣ 2 ^ m - 1 := by
  have := Fact.mk hp
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := pow_orderOf_eq_one (2 : ZMod p)
    rw [hord, h, zero_pow (by omega)] at this
    exact zero_ne_one this
  refine ⟨hord ▸ ZMod.orderOf_dvd_card_sub_one h20, ?_⟩
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub h1]
  rw [← hord, pow_orderOf_eq_one, sub_self]

/-- `2^d - 1 ∣ 2^n - 1` when `d ∣ n`. -/
theorem two_pow_sub_one_dvd {d n : ℕ} (h : d ∣ n) : 2 ^ d - 1 ∣ 2 ^ n - 1 := by
  exact Nat.pow_sub_one_dvd_pow_sub_one 2 h

/-- A prime `p > 2n` with `ord_p(2) ∣ n` bounds `P(2^n - 1)` from below. -/
theorem two_mul_lt_of_prime {n p d : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hpd : p ∣ 2 ^ d - 1) (hd : d ∣ n) (hlt : 2 * n < p) :
    2 * n < (2 ^ n - 1).maxPrimeFac := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact lt_of_lt_of_le hlt
    (Nat.le_maxPrimeFac (by omega) hp (hpd.trans (two_pow_sub_one_dvd hd)))

/-- If `n ≥ 2`, `n ≠ 6`, and `n + 1` is not a prime modulo which `2` has order `n`, then
`2n < P(2^n - 1)`: Bang's prime `p = kn + 1` has `k ≥ 2`. -/
theorem two_mul_lt_of_not_primitiveRoot {n : ℕ} (hn : 2 ≤ n) (h6 : n ≠ 6)
    (h : ¬ ((n + 1).Prime ∧ orderOf (2 : ZMod (n + 1)) = n)) :
    2 * n < (2 ^ n - 1).maxPrimeFac := by
  obtain ⟨p, hp, hord⟩ := exists_prime_orderOf_two_eq n hn h6
  obtain ⟨⟨k, hk⟩, hpd⟩ := dvd_of_orderOf_two hp hord (by omega)
  have hp2 := hp.two_le
  have hk0 : k ≠ 0 := by
    rintro rfl
    omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    have hpn : p = n + 1 := by omega
    subst hpn
    exact h ⟨hp, hord⟩
  have hlt : 2 * n < p := by
    have hk2 : 2 ≤ k := by omega
    have : 2 * n ≤ n * k := by nlinarith
    omega
  exact two_mul_lt_of_prime (by omega) hp hpd dvd_rfl hlt

/-- If `n ≥ 3`, `n ≠ 6` and `n % 4 = 2`, then `2n < P(2^n - 1)`. When `n + 1` is a prime with
primitive root `2`, Bang's prime `r` for the odd `m = n / 2` has `r ≡ 1 (mod 2m)` and `r ≠ n + 1`,
so `r ≥ 2n + 1`. -/
theorem two_mul_lt_of_mod_four_eq_two {n : ℕ} (hn : 3 ≤ n) (h6 : n ≠ 6) (h4 : n % 4 = 2) :
    2 * n < (2 ^ n - 1).maxPrimeFac := by
  by_cases h : (n + 1).Prime ∧ orderOf (2 : ZMod (n + 1)) = n
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hmodd : m % 2 = 1 := by omega
    obtain ⟨r, hr, hord⟩ := exists_prime_orderOf_two_eq m (by omega) (by omega)
    obtain ⟨⟨k, hk⟩, hrd⟩ := dvd_of_orderOf_two hr hord (by omega)
    have hr2 := hr.two_le
    have hrne2 : r ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      obtain ⟨a, ha⟩ := h2m
      obtain ⟨b, hb⟩ := hrd
      omega
    have hrodd : r % 2 = 1 := Nat.odd_iff.1 (hr.odd_of_ne_two hrne2)
    have hkeven : k % 2 = 0 := by
      have hmk : (m * k) % 2 = 0 := by omega
      rw [Nat.mul_mod, hmodd, one_mul, Nat.mod_mod] at hmk
      exact hmk
    have hk0 : k ≠ 0 := by
      rintro rfl
      omega
    have hk2 : k ≠ 2 := by
      rintro rfl
      have hrn : r = n + 1 := by omega
      subst hrn
      omega
    have hlt : 2 * n < r := by
      have hk4 : 4 ≤ k := by omega
      have : 4 * m ≤ m * k := by nlinarith
      omega
    exact two_mul_lt_of_prime (by omega) hr hrd ⟨2, by omega⟩ hlt
  · exact two_mul_lt_of_not_primitiveRoot (by omega) h6 h

/-- If `p ≡ ±1 (mod 8)` is prime, then `2` is a square modulo `p`, so it is not a primitive
root. -/
theorem orderOf_two_ne_of_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 7) :
    orderOf (2 : ZMod p) ≠ p - 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpodd : p % 2 = 1 := by omega
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hp2).2 h8
  intro hord
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := pow_orderOf_eq_one (2 : ZMod p)
    rw [hord, h, zero_pow (by omega)] at this
    exact zero_ne_one this
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h20 (by rw [hx, mul_zero])
  have hpow : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [hx, ← pow_two, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  exact pow_ne_one_of_lt_orderOf (by omega) (by rw [hord]; omega) hpow

/-- **Partial Schinzel.** If `n ≥ 3`, `n ≠ 6` and `n % 8 ≠ 4`, then `2n < P(2^n - 1)`. -/
theorem two_mul_lt_of_mod_eight_ne_four {n : ℕ} (hn : 3 ≤ n) (h6 : n ≠ 6) (h8 : n % 8 ≠ 4) :
    2 * n < (2 ^ n - 1).maxPrimeFac := by
  by_cases h : (n + 1).Prime ∧ orderOf (2 : ZMod (n + 1)) = n
  · have hodd : (n + 1) % 2 = 1 := Nat.odd_iff.1 (h.1.odd_of_ne_two (by omega))
    rcases (by omega : n % 4 = 2 ∨ n % 8 = 0) with h4 | h0
    · exact two_mul_lt_of_mod_four_eq_two hn h6 h4
    · exact absurd (by simpa using h.2) (orderOf_two_ne_of_mod_eight h.1 (Or.inl (by omega)))
  · exact two_mul_lt_of_not_primitiveRoot (by omega) h6 h

/-- **Reduction of Schinzel's theorem.** For `n > 12`, either `2n < P(2^n - 1)`, or `n % 8 = 4`,
`n + 1` is prime and `2` has order `n` modulo `n + 1`. -/
theorem schinzel_or_aurifeuillian {n : ℕ} (hn : 12 < n) :
    2 * n < (2 ^ n - 1).maxPrimeFac ∨
      (n % 8 = 4 ∧ (n + 1).Prime ∧ orderOf (2 : ZMod (n + 1)) = n) := by
  by_cases h8 : n % 8 = 4
  · by_cases h : (n + 1).Prime ∧ orderOf (2 : ZMod (n + 1)) = n
    · exact Or.inr ⟨h8, h⟩
    · exact Or.inl (two_mul_lt_of_not_primitiveRoot (by omega) (by omega) h)
  · exact Or.inl (two_mul_lt_of_mod_eight_ne_four (by omega) (by omega) h8)

/-- FC's `erdos_977.variants.schinzel` follows from its Aurifeuillian case: `n > 12`,
`n % 8 = 4`, `n + 1` prime and `2` of order `n` modulo `n + 1`. -/
theorem schinzel_of_aurifeuillian
    (h : ∀ n : ℕ, 12 < n → n % 8 = 4 → (n + 1).Prime → orderOf (2 : ZMod (n + 1)) = n →
      2 * n < Nat.maxPrimeFac (2 ^ n - 1)) :
    type_of% @_root_.Erdos977.erdos_977.variants.schinzel := by
  intro n hn
  rcases schinzel_or_aurifeuillian hn with h' | ⟨h8, hp, hord⟩
  · exact h'
  · exact h n hn h8 hp hord

end ErdosSwarm.Erdos977
