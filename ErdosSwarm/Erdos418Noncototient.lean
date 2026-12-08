import ErdosSwarm.Erdos418Reduction
import ErdosSwarm.Erdos418Covering
import ErdosSwarm.Erdos418TotientCheck

/-!
# Erdős Problem 418: Browkin–Schinzel's noncototients `2 ^ (k + 1) * 509203`

Formal Conjectures credits Browkin and Schinzel (1995) with this family. The proof assembles the
accepted #418 lemmas:

* `Erdos418Reduction`: for `n = 2 ^ a * t` with `a > 0` and `t` odd,
  `n - φ n = 2 ^ (a - 1) * (2 * t - φ t)`; odd `n > 1` gives odd `n - φ n`; if
  `φ t ≡ 2 [MOD 4]` then `t = q ^ b` with `q ≡ 3 [MOD 4]` prime, and
  `2 * q ^ b - φ (q ^ b) = q ^ (b - 1) * (q + 1)`.
* `Erdos418Covering`: `509203` is prime and `509203 * 2 ^ j - 1` is composite for `j ≥ 1`.
* `Erdos418TotientCheck`: no odd `t` has `2 * t - φ t = 2 * 509203`.

`sub_totient_ne_two_pow_mul` runs the argument for any odd prime `P` with `P + 1` not a power of
two. If `n - φ n = 2 ^ (k + 1) * P`, then `n` is even and `n ≠ 2 ^ a`, so `n = 2 ^ a * t` with
`t > 1` odd. If `4 ∣ φ t`, the odd part of `2 * t - φ t` is `(2 * t - φ t) / 2`, which forces
`2 * t - φ t = 2 * P`. Otherwise `t = q ^ b`, and the odd divisor `q ^ (b - 1)` of
`q ^ (b - 1) * (q + 1)` divides `P`. For `b = 1`, `q = P * 2 ^ j - 1` with `j ≥ 1`. For `b ≥ 2`,
`q = P` and `b = 2`, so `P + 1` would be a power of two.

Main results: `variants_soln` (`Erdos418.erdos_418.variants.soln`) and `infinite_noncototient`
(`Erdos418.erdos_418`).
-/

namespace ErdosSwarm.Erdos418

/-- Two odd numbers whose products with powers of two agree are equal. -/
theorem eq_of_two_pow_mul_eq {i j x y : ℕ} (hx : Odd x) (hy : Odd y)
    (h : 2 ^ i * x = 2 ^ j * y) : x = y := by
  apply Nat.dvd_antisymm
  · exact (Nat.Coprime.pow_right j hx.coprime_two_right).dvd_of_dvd_mul_left
      ⟨2 ^ i, by rw [← h]; ring⟩
  · exact (Nat.Coprime.pow_right i hy.coprime_two_right).dvd_of_dvd_mul_left
      ⟨2 ^ j, by rw [h]; ring⟩

/-- The Browkin–Schinzel argument for an odd prime `P` with `P + 1` not a power of two, given
the covering input for `P * 2 ^ j - 1` and the odd totient check `2 * t - φ t ≠ 2 * P`. -/
theorem sub_totient_ne_two_pow_mul {P : ℕ} (hP : P.Prime) (hPodd : Odd P)
    (hP1 : ∀ i : ℕ, P + 1 ≠ 2 ^ i)
    (hcov : ∀ j : ℕ, 1 ≤ j → ¬ (P * 2 ^ j - 1).Prime)
    (hC : ∀ t : ℕ, Odd t → 2 * t - t.totient ≠ 2 * P)
    (k n : ℕ) : n - n.totient ≠ 2 ^ (k + 1) * P := by
  intro h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
    exact hP.ne_zero h
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨a, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have ha : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp at hev
        exact absurd hev (Nat.not_even_iff_odd.mpr ht)
      · exact ha
    rw [two_pow_mul_sub_totient ha ht] at h
    rcases (show t = 1 ∨ 1 < t by obtain ⟨s, hs⟩ := ht; omega) with rfl | ht1
    · simp at h
      have hdvd : P ∣ 2 ^ (a - 1) := ⟨2 ^ (k + 1), by rw [h]; ring⟩
      have := (Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).mp (hP.dvd_of_dvd_pow hdvd)
      subst this
      exact absurd hPodd (by decide)
    have hlt : t.totient < t := Nat.totient_lt t ht1
    have hev' : Even t.totient := Nat.totient_even (by obtain ⟨s, hs⟩ := ht; omega)
    obtain hmod | hmod : t.totient % 4 = 0 ∨ t.totient % 4 = 2 := by
      obtain ⟨r, hr⟩ := hev'; omega
    · apply hC t ht
      obtain ⟨c, hc⟩ : ∃ c, 2 * t - t.totient = 2 * c := ⟨(2 * t - t.totient) / 2, by omega⟩
      have hcodd : Odd c := by
        obtain ⟨s, hs⟩ := ht
        rw [Nat.odd_iff]; omega
      rw [hc] at h ⊢
      have h' : 2 ^ a * c = 2 ^ (k + 1) * P := by
        rw [← h, show a = (a - 1) + 1 by omega, Nat.add_sub_cancel, pow_succ]; ring
      rw [eq_of_two_pow_mul_eq hcodd hPodd h']
    · obtain ⟨q, b, hq, hq4, hb, rfl⟩ := eq_prime_pow_of_totient_mod_four ht hmod
      rw [two_mul_prime_pow_sub_totient hq hb] at h
      have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
      have hqb : q ^ (b - 1) ∣ P := by
        have hd : q ^ (b - 1) ∣ 2 ^ (k + 1) * P := ⟨2 ^ (a - 1) * (q + 1), by rw [← h]; ring⟩
        exact (Nat.Coprime.pow (b - 1) (k + 1) hqodd.coprime_two_right).dvd_of_dvd_mul_left hd
      rcases (show b = 1 ∨ 2 ≤ b by omega) with rfl | hb2
      · simp only [Nat.sub_self, pow_zero, one_mul] at h
        have hPq : P ∣ q + 1 := by
          have hd : P ∣ 2 ^ (a - 1) * (q + 1) := ⟨2 ^ (k + 1), by rw [h]; ring⟩
          exact (Nat.Coprime.pow_right (a - 1) hPodd.coprime_two_right).dvd_of_dvd_mul_left hd
        obtain ⟨s, hs⟩ := hPq
        rw [hs] at h
        have h2 : 2 ^ (a - 1) * s = 2 ^ (k + 1) := by
          apply Nat.eq_of_mul_eq_mul_left hP.pos
          linear_combination h
        obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (⟨2 ^ (a - 1), by rw [← h2]; ring⟩ : s ∣ 2 ^ (k + 1))
        have hj : 1 ≤ j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · rw [pow_zero, mul_one] at hs
            obtain ⟨u, hu⟩ := hqodd
            obtain ⟨v, hv⟩ := hPodd
            omega
          · exact hj
        apply hcov j hj
        rw [show P * 2 ^ j - 1 = q by omega]
        exact hq
      · have hqP : q ∣ P := (dvd_pow_self q (by omega : b - 1 ≠ 0)).trans hqb
        have hqeq : q = P := (Nat.prime_dvd_prime_iff_eq hq hP).mp hqP
        subst hqeq
        have hb' : b - 1 = 1 := by
          have := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp
            (by simpa using hqb : q ^ (b - 1) ∣ q ^ 1)
          omega
        rw [hb', pow_one] at h
        have h2 : 2 ^ (a - 1) * (q + 1) = 2 ^ (k + 1) := by
          apply Nat.eq_of_mul_eq_mul_left hq.pos
          linear_combination h
        obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (⟨2 ^ (a - 1), by rw [← h2]; ring⟩ : q + 1 ∣ 2 ^ (k + 1))
        exact hP1 i hi
  · rcases (show n = 1 ∨ 1 < n by omega) with rfl | h1
    · simp at h
      exact hP.ne_zero h
    · have hodd' := odd_sub_totient hodd h1
      rw [h] at hodd'
      exact (Nat.not_even_iff_odd.mpr hodd') (by simp [Nat.even_pow])

/-- `509204 = 4 * 127301` is not a power of two. -/
theorem succ_509203_ne_two_pow (i : ℕ) : 509203 + 1 ≠ 2 ^ i := by
  intro hi
  have hi19 : i < 19 := by
    by_contra hc
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hc)
    rw [← hi] at this
    norm_num at this
  interval_cases i <;> norm_num at hi

/-- Browkin–Schinzel: `2 ^ (k + 1) * 509203` is never of the form `n - φ n`. -/
theorem sub_totient_ne_two_pow_succ_mul_509203 (k n : ℕ) :
    n - n.totient ≠ 2 ^ (k + 1) * 509203 :=
  sub_totient_ne_two_pow_mul prime_509203 (by decide) succ_509203_ne_two_pow
    not_prime_509203_mul_two_pow_sub_one two_mul_sub_totient_ne k n

/-- The pinned `Erdos418.erdos_418.variants.soln`. -/
theorem variants_soln :
    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ := by
  rintro _ ⟨k, rfl⟩ ⟨n, hn⟩
  exact sub_totient_ne_two_pow_succ_mul_509203 k n hn

/-- The pinned `Erdos418.erdos_418`: there are infinitely many noncototients. -/
theorem infinite_noncototient : { (n - n.totient : ℕ) | n }ᶜ.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ (k + 1) * 509203)
    (fun x y hxy => by simpa using hxy) (fun k => variants_soln ⟨k, rfl⟩)

end ErdosSwarm.Erdos418
