import FormalConjectures.ErdosProblems.«1209»

/-!
# Erdős #1209 `parts.iii.a`: no `n` makes every `n + 2 ^ (2 ^ k)` prime

FC `Erdos1209.erdos_1209.parts.iii.a` states `¬ ∃ n : ℕ, ∀ k : ℕ, (n + 2 ^ (2 ^ k)).Prime`.

* `n = 0`: `0 + 2 ^ (2 ^ 1) = 4` is not prime.
* `n = 1`: `1 + 2 ^ (2 ^ 5) = 4294967297 = 641 · 6700417` (Euler).
* `n ≥ 2`: suppose `p = n + 2 ^ (2 ^ n)` is prime and write `p - 1 = 2 ^ a · m` with `m` odd. Then
  `p - 1 = (n - 1) + 2 ^ (2 ^ n)` and `2 ^ (n + 1) ∣ 2 ^ (2 ^ n)`, while `0 < n - 1 < 2 ^ (n + 1)`,
  so `2 ^ (n + 1) ∤ p - 1` and `a ≤ n`. By Euler, `m ∣ 2 ^ φ(m) - 1`, so
  `p - 1 ∣ e := 2 ^ n · (2 ^ φ(m) - 1)` and `2 ^ (n + φ(m)) = 2 ^ n + e`. Fermat's little theorem
  (`p > 2`) gives `2 ^ (2 ^ (n + φ(m))) ≡ 2 ^ (2 ^ n) (mod p)`, so `p ∣ n + 2 ^ (2 ^ (n + φ(m)))`.
  That number is prime and larger than `p` (as `φ(m) ≥ 1`), which is impossible.
-/

namespace ErdosSwarm.Erdos1209

/-- The case `n ≥ 2`: `n + 2 ^ (2 ^ (n + φ m))` is a proper multiple of the prime
`p = n + 2 ^ (2 ^ n)`, where `m` is the odd part of `p - 1`. -/
theorem false_of_two_le {n : ℕ} (h2 : 2 ≤ n)
    (hn : ∀ k : ℕ, (n + 2 ^ (2 ^ k)).Prime) : False := by
  obtain ⟨p, hpdef⟩ : ∃ p, p = n + 2 ^ (2 ^ n) := ⟨_, rfl⟩
  have hp : p.Prime := hpdef ▸ hn n
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hbig : 2 ^ n < 2 ^ (2 ^ n) := Nat.lt_two_pow_self
  have hp1 : p - 1 ≠ 0 := by omega
  obtain ⟨a, m, hm, hpm⟩ := Nat.exists_eq_two_pow_mul_odd hp1
  -- the power of `2` in `p - 1` is at most `n`
  have ha : a ≤ n := by
    by_contra hlt
    have h1 : 2 ^ (n + 1) ∣ p - 1 :=
      hpm ▸ Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) m
    have h2 : 2 ^ (n + 1) ∣ 2 ^ (2 ^ n) := Nat.pow_dvd_pow 2 (by omega)
    have h3' : p - 1 = (n - 1) + 2 ^ (2 ^ n) := by omega
    rw [h3'] at h1
    have h4 : 2 ^ (n + 1) ∣ n - 1 := (Nat.dvd_add_left h2).mp h1
    have h5 := Nat.le_of_dvd (by omega) h4
    have h6 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- Euler's theorem for the odd part `m`
  have hm0 : 0 < m := hm.pos
  have hmd : m ∣ 2 ^ Nat.totient m - 1 :=
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hm)).symm
  have hde : p - 1 ∣ 2 ^ n * (2 ^ Nat.totient m - 1) := by
    rw [hpm]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ha) hmd
  obtain ⟨c, hc⟩ := hde
  have hexp : 2 ^ (n + Nat.totient m) = 2 ^ n + (p - 1) * c := by
    have h1 : 1 ≤ 2 ^ Nat.totient m := Nat.one_le_two_pow
    have h2 : 2 ^ n ≤ 2 ^ n * 2 ^ Nat.totient m := Nat.le_mul_of_pos_right _ h1
    rw [← hc, pow_add, Nat.mul_sub, mul_one]
    omega
  -- Fermat's little theorem modulo the odd prime `p`
  have : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h')
    omega
  have hdvd : p ∣ n + 2 ^ (2 ^ (n + Nat.totient m)) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hexp, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one htwo, one_pow, mul_one]
    have h : ((n + 2 ^ (2 ^ n) : ℕ) : ZMod p) = 0 := by
      rw [← hpdef]
      exact ZMod.natCast_self p
    push_cast at h
    exact h
  have hlt : p < n + 2 ^ (2 ^ (n + Nat.totient m)) := by
    have ht : 0 < Nat.totient m := Nat.totient_pos.mpr hm0
    have h1 : 2 ^ n < 2 ^ (n + Nat.totient m) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (2 ^ n) < 2 ^ (2 ^ (n + Nat.totient m)) :=
      Nat.pow_lt_pow_right (by norm_num) h1
    omega
  have := (Nat.prime_dvd_prime_iff_eq hp (hn (n + Nat.totient m))).mp hdvd
  omega

/-- Erdős #1209, `parts.iii.a`: there is no `n` such that `n + 2 ^ (2 ^ k)` is prime for every
`k`. -/
theorem parts_iii_a : type_of% @_root_.Erdos1209.erdos_1209.parts.iii.a := by
  rintro ⟨n, hn⟩
  rcases Nat.lt_or_ge n 2 with hlt | h2
  · interval_cases n
    · exact absurd (hn 1) (by norm_num)
    · exact absurd (hn 5) (by norm_num)
  · exact false_of_two_le h2 hn

end ErdosSwarm.Erdos1209
