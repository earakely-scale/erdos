import Mathlib

/-!
# Erdős Problem 418: the cototient reduction behind Browkin–Schinzel

Step B1 of the plan for the main statement `Erdos418.erdos_418` (the values `n - φ n` miss
infinitely many naturals). Browkin and Schinzel show that `2^k·509203` is never `n - φ n` for
`k ≥ 1`; these are the four arithmetic facts that reduce that to two finite checks.

* `two_pow_mul_sub_totient`: for `a > 0` and odd `t`, `2^a·t - φ(2^a·t) = 2^(a-1)·(2t - φ t)`,
  since `φ(2^a·t) = 2^(a-1)·φ t`.
* `eq_prime_pow_of_totient_mod_four`: an odd `t` with `φ t ≡ 2 (mod 4)` is `q^b` with `b > 0` and
  `q ≡ 3 (mod 4)` prime. Write `t = q^b·s` with `q ∤ s`; if `s > 1` then `φ(q^b)` and `φ s` are
  both even, so `4 ∣ φ t`. So `t = q^b`, and `φ t = q^(b-1)·(q-1)` is `≡ 0 (mod 4)` when
  `q ≡ 1 (mod 4)`.
* `two_mul_prime_pow_sub_totient`: `2q^b - φ(q^b) = q^(b-1)·(q+1)` for prime `q` and `b > 0`.
* `odd_sub_totient`: for odd `n > 1`, `φ n` is even, so `n - φ n` is odd.
-/

open scoped Nat

namespace ErdosSwarm.Erdos418

/-- For `a > 0` and odd `t`, `2^a·t - φ(2^a·t) = 2^(a-1)·(2t - φ t)`. -/
theorem two_pow_mul_sub_totient {a t : ℕ} (ha : 0 < a) (ht : Odd t) :
    2 ^ a * t - φ (2 ^ a * t) = 2 ^ (a - 1) * (2 * t - φ t) := by
  have hcop : Nat.Coprime (2 ^ a) t :=
    Nat.Coprime.pow_left a ((Nat.coprime_two_left).mpr ht)
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have h2 : φ (2 ^ (c + 1)) = 2 ^ c := by
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  rw [Nat.totient_mul hcop, h2, Nat.add_sub_cancel, Nat.mul_sub,
    show 2 ^ (c + 1) * t = 2 ^ c * (2 * t) by ring]

/-- An odd `t` with `φ t ≡ 2 (mod 4)` is a positive power of a prime `q ≡ 3 (mod 4)`. -/
theorem eq_prime_pow_of_totient_mod_four {t : ℕ} (ht : Odd t) (h : φ t % 4 = 2) :
    ∃ q b, q.Prime ∧ q % 4 = 3 ∧ 0 < b ∧ t = q ^ b := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have ht1 : t ≠ 1 := by
    rintro rfl
    simp at h
  obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd ht1
  obtain ⟨b, s, hqs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0 q hq.ne_one
  have hqb : Odd (q ^ b) := (Nat.odd_mul.mp ht).1
  have hs : Odd s := (Nat.odd_mul.mp ht).2
  have hb : b ≠ 0 := by
    rintro rfl
    exact hqs (by simpa using hqt)
  have hqo : Odd q := Odd.of_dvd_nat hqb (dvd_pow_self q hb)
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    rcases hqo with ⟨r, hr⟩
    omega
  have hcop : Nat.Coprime (q ^ b) s :=
    Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqs)
  rw [Nat.totient_mul hcop] at h
  rcases eq_or_ne s 1 with rfl | hs1
  · -- `t = q^(j+1)`: `φ t = q^j·(q-1)`, which is `≡ 0 (mod 4)` if `q ≡ 1 (mod 4)`.
    refine ⟨q, b, hq, ?_, Nat.pos_of_ne_zero hb, by simp⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hq, Nat.totient_one, mul_one] at h
    by_contra hq4
    have h4 : 4 ∣ q - 1 := by
      rcases hqo with ⟨r, hr⟩
      omega
    have : 4 ∣ q ^ j * (q - 1) := h4.mul_left _
    omega
  · -- Two coprime odd parts above `2`: both totients are even, so `4 ∣ φ t`.
    exfalso
    have hs3 : 2 < s := by
      rcases hs with ⟨r, hr⟩
      have : s ≠ 0 := by
        rintro rfl
        simp at hqs
      omega
    have hqb3 : 2 < q ^ b :=
      lt_of_lt_of_le (by omega) (hq3.trans (Nat.le_self_pow hb q))
    obtain ⟨u, hu⟩ := Nat.totient_even hqb3
    obtain ⟨v, hv⟩ := Nat.totient_even hs3
    rw [hu, hv] at h
    have : (u + u) * (v + v) = 4 * (u * v) := by ring
    omega

/-- For prime `q` and `b > 0`, `2q^b - φ(q^b) = q^(b-1)·(q+1)`. -/
theorem two_mul_prime_pow_sub_totient {q b : ℕ} (hq : q.Prime) (hb : 0 < b) :
    2 * q ^ b - φ (q ^ b) = q ^ (b - 1) * (q + 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
  rw [Nat.totient_prime_pow_succ hq, Nat.add_sub_cancel, Nat.add_sub_cancel]
  apply Nat.sub_eq_of_eq_add
  ring

/-- For odd `n > 1`, `n - φ n` is odd. -/
theorem odd_sub_totient {n : ℕ} (hn : Odd n) (h1 : 1 < n) : Odd (n - φ n) := by
  have h2 : 2 < n := by
    rcases hn with ⟨r, hr⟩
    omega
  exact Nat.Odd.sub_even (Nat.totient_le n) hn (Nat.totient_even h2)

end ErdosSwarm.Erdos418
