import Mathlib
import FormalConjectures.ErdosProblems.«1074»

/-!
# Erdős #1074: there are infinitely many EHS numbers and infinitely many Pillai primes

FC's `Erdos1074.EHSNumbers` is the set of `m ≥ 1` with a prime `p ∣ m! + 1`, `p ≢ 1 (mod m)`.
FC's `Erdos1074.PillaiPrimes` is the set of primes `p` with such an `m ≥ 1`.
This file proves both sets infinite (Erdős, Hardy and Subbarao):
`ehsNumbers_infinite` and `pillaiPrimes_infinite`.

Proof. By Wilson's theorem, if `k + m + 1 = p` with `p` prime then `k! m! ≡ (-1)^(m+1) (mod p)`
(`factorial_mul_factorial_eq`). Take `k` odd with `2k + 1` composite (`k = 6t + 1`, `t ≥ 1`)
and a prime `p ∣ k! + 1`. Then `p > k`, `p` is odd, and `m = p - 1 - k` is odd, so
`m! ≡ -1 (mod p)`. If `p ≡ 1` modulo both `k` and `m`, then `k ∣ m` and `m ∣ k`
(as `p - 1 = k + m`), so `m = k` and `p = 2k + 1`, which is not prime. Hence `p` is a Pillai
prime with `p > k`, and `k` or `m` is an EHS number `n` with `p ∣ n! + 1`. Choosing
`k > a! + a` forces `n > a`, since `n ≤ a` would give `p ≤ n! + 1 ≤ k`.

Everything here is checked by Lean, on the axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos1074

open scoped Nat

/-- Wilson's theorem, split: if `k + m + 1 = p` with `p` prime, then
`k! m! ≡ (-1)^(m+1) (mod p)`. -/
theorem factorial_mul_factorial_eq {p : ℕ} [Fact p.Prime] :
    ∀ m k : ℕ, k + m + 1 = p → ((k ! : ℕ) : ZMod p) * ((m ! : ℕ) : ZMod p) = (-1) ^ (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have : k = p - 1 := by omega
    subst this
    simp [ZMod.wilsons_lemma]
  | succ m ih =>
    intro k hk
    have h := ih (k + 1) (by omega)
    have hc : ((k + 1 : ℕ) : ZMod p) = -((m + 1 : ℕ) : ZMod p) := by
      have : ((k + 1 : ℕ) : ZMod p) + ((m + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show k + 1 + (m + 1) = p by omega, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left this
    rw [Nat.factorial_succ, Nat.cast_mul, hc] at h
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    linear_combination (-1 : ZMod p) * h

/-- A prime divisor of `k! + 1` exceeds `k`. -/
theorem lt_of_dvd_factorial_add_one {p k : ℕ} (hp : p.Prime) (h : p ∣ k ! + 1) : k < p := by
  by_contra hle
  have h1 : p ∣ k ! := Nat.dvd_factorial hp.pos (by omega)
  have : p ∣ 1 := (Nat.dvd_add_right h1).1 h
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

/-- The core step: for odd `k` with `2k + 1` not prime and a prime `p ∣ k! + 1`, some `n ≥ 1`
has `p ≢ 1 (mod n)` and `p ∣ n! + 1` (`n = k` or `n = p - 1 - k`). -/
theorem exists_of_dvd_factorial_add_one {p k : ℕ} (hp : p.Prime) (hk : Odd k)
    (hk2 : ¬ (2 * k + 1).Prime) (h : p ∣ k ! + 1) :
    ∃ n, 1 ≤ n ∧ ¬ p ≡ 1 [MOD n] ∧ p ∣ n ! + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hkp := lt_of_dvd_factorial_add_one hp h
  have hk3 : 3 ≤ k := by
    obtain ⟨j, rfl⟩ := hk
    rcases Nat.lt_or_ge j 1 with hj | hj
    · exfalso; apply hk2; interval_cases j; norm_num
    · omega
  have hp2 : p ≠ 2 := by omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  set m := p - 1 - k with hm
  have hkm : k + m + 1 = p := by omega
  have hmodd : Odd m := by
    obtain ⟨a, ha⟩ := hk
    obtain ⟨b, hb⟩ := hpodd
    exact ⟨b - a - 1, by omega⟩
  have hm1 : 1 ≤ m := hmodd.pos
  -- `m! ≡ -1 (mod p)`.
  have hkz : ((k ! : ℕ) : ZMod p) = -1 := by
    have : ((k ! + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at this
    linear_combination this
  have hmz : ((m ! : ℕ) : ZMod p) = -1 := by
    have hw := factorial_mul_factorial_eq m k hkm
    rw [hkz, (Nat.even_add_one.2 (Nat.not_even_iff_odd.2 hmodd)).neg_one_pow] at hw
    linear_combination -hw
  have hmdvd : p ∣ m ! + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hmz]; ring
  by_cases hkmod : p ≡ 1 [MOD k]
  · refine ⟨m, hm1, ?_, hmdvd⟩
    intro hmmod
    have h1 : k ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).1 hkmod.symm
    have h2 : m ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).1 hmmod.symm
    rw [show p - 1 = k + m by omega] at h1 h2
    have hkm' : k ∣ m := (Nat.dvd_add_right (dvd_refl k)).1 h1
    have hmk : m ∣ k := (Nat.dvd_add_left (dvd_refl m)).1 h2
    have := Nat.dvd_antisymm hkm' hmk
    apply hk2
    rw [show 2 * k + 1 = p by omega]
    exact hp
  · exact ⟨k, by omega, hkmod, h⟩

/-- For every `a` there are an EHS witness `n > a` and a prime `p > a` sharing it:
`p ≢ 1 (mod n)` and `p ∣ n! + 1`. -/
theorem exists_large (a : ℕ) :
    ∃ p n, p.Prime ∧ a < p ∧ a < n ∧ 1 ≤ n ∧ ¬ p ≡ 1 [MOD n] ∧ p ∣ n ! + 1 := by
  set t := a ! + a + 1 with ht
  set k := 6 * t + 1 with hkdef
  have hk : Odd k := ⟨3 * t, by omega⟩
  have hk2 : ¬ (2 * k + 1).Prime := by
    intro hpr
    have h3 : 3 ∣ 2 * k + 1 := ⟨4 * t + 1, by omega⟩
    rcases (Nat.Prime.eq_one_or_self_of_dvd hpr 3 h3) with h | h <;> omega
  set p := (k ! + 1).minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by have := Nat.factorial_pos k; omega)
  have hpd : p ∣ k ! + 1 := Nat.minFac_dvd _
  have hkp := lt_of_dvd_factorial_add_one hp hpd
  obtain ⟨n, hn1, hnmod, hnd⟩ := exists_of_dvd_factorial_add_one hp hk hk2 hpd
  refine ⟨p, n, hp, by omega, ?_, hn1, hnmod, hnd⟩
  by_contra hna
  have h1 : n ! ≤ a ! := Nat.factorial_le (Nat.le_of_not_lt hna)
  have h2 : p ≤ n ! + 1 := Nat.le_of_dvd (by omega) hnd
  omega

/-- FC's `Erdos1074.erdos_1074.variants.EHSNumbers_infinite`. -/
theorem ehsNumbers_infinite : Erdos1074.EHSNumbers.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨p, n, hp, -, han, hn1, hnmod, hnd⟩ := exists_large a
  exact ⟨n, ⟨hn1, p, hp, hnmod, hnd⟩, han⟩

/-- FC's `Erdos1074.erdos_1074.variants.PillaiPrimes_infinite`. -/
theorem pillaiPrimes_infinite : Erdos1074.PillaiPrimes.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨p, n, hp, hap, -, hn1, hnmod, hnd⟩ := exists_large a
  exact ⟨p, ⟨hp, n, hn1, hnmod, hnd⟩, hap⟩

end ErdosSwarm.Erdos1074
