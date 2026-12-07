import FormalConjectures.ErdosProblems.«828»

/-!
# Erdős Problem 828: `φ(n) ∣ n` exactly when `n ≤ 1` or `n = 2^a·3^b` with `a > 0`

The textbook variant `Erdos828.erdos_828.variants.phi_dvd_self_iff_pow2_pow3`.

* (⇐) `φ(2^(c+1)) = 2^c`, and `φ(3^(b+1)) = 3^b·2`, so `φ(2^(c+1)·3^b)` is `2^c` (`b = 0`) or
  `2^c·3^(b-1)·2` (`b > 0`). Both divide `2^(c+1)·3^b`.
* (⇒) Let `n > 1` with `φ n ∣ n`. If `n` is odd then `n ≥ 3`, so `φ n` is even and `2 ∣ n`, which
  is impossible. So `n = 2^(c+1)·m` with `m` odd, and `φ n = 2^c·φ m ∣ 2^c·(2m)` gives `φ m ∣ 2m`.
* For odd `m` with `φ m ∣ 2m`, `m` is a power of `3` (`eq_three_pow_of_totient_dvd_two_mul`). Take
  a prime `p ∣ m` and write `m = p^k·m'` with `p ∤ m'`, so `k ≥ 1` and `p` is odd. If `m' > 1` then
  `φ(p^k)` and `φ m'` are both even, so `4 ∣ φ m ∣ 2m` and `m` is even, which is impossible. So
  `m = p^(j+1)` and `p^j·(p-1) ∣ p^j·(2p)`, so `p - 1 ∣ 2p = 2(p-1) + 2`, so `p - 1 ∣ 2` and
  `p = 3`.
-/

open scoped Nat

namespace ErdosSwarm.Erdos828

/-- An odd `m` with `φ m ∣ 2m` is a power of `3`. -/
lemma eq_three_pow_of_totient_dvd_two_mul {m : ℕ} (hm : Odd m) (h : φ m ∣ 2 * m) :
    ∃ b, m = 3 ^ b := by
  rcases eq_or_ne m 1 with rfl | hm1
  · exact ⟨0, by simp⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨k, m', hpm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have hpk : Odd (p ^ k) := (Nat.odd_mul.mp hm).1
  have hm' : Odd m' := (Nat.odd_mul.mp hm).2
  have hk : k ≠ 0 := by
    rintro rfl
    exact hpm' (by simpa using hpm)
  have hp3 : 3 ≤ p := by
    have hpo : Odd p := Odd.of_dvd_nat hpk (dvd_pow_self p hk)
    have := hp.two_le
    rcases hpo with ⟨r, hr⟩
    omega
  have hcop : Nat.Coprime (p ^ k) m' :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm')
  rw [Nat.totient_mul hcop] at h
  rcases eq_or_ne m' 1 with rfl | hm'1
  · -- `m = p^(j+1)`: then `p - 1 ∣ 2`, so `p = 3`.
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp, Nat.totient_one, mul_one, mul_one] at h
    have h' : p ^ j * (p - 1) ∣ p ^ j * (2 * p) := by
      rw [show p ^ j * (2 * p) = 2 * p ^ (j + 1) by ring]
      exact h
    have h1 : p - 1 ∣ 2 * p := Nat.dvd_of_mul_dvd_mul_left (by positivity) h'
    have h2 : p - 1 ∣ 2 := by
      rw [show 2 * p = (p - 1) * 2 + 2 by omega] at h1
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h1
    have := Nat.le_of_dvd (by norm_num) h2
    obtain rfl : p = 3 := by omega
    exact ⟨j + 1, by simp⟩
  · -- Two coprime odd parts above `2`: `4 ∣ φ m ∣ 2m`, so `m` is even.
    exfalso
    have hm'3 : 2 < m' := by
      rcases hm' with ⟨r, hr⟩
      have : m' ≠ 0 := by rintro rfl; simp at hpm'
      omega
    have hpk3 : 2 < p ^ k :=
      lt_of_lt_of_le (by omega) (hp3.trans (Nat.le_self_pow hk p))
    obtain ⟨u, hu⟩ := Nat.totient_even hpk3
    obtain ⟨v, hv⟩ := Nat.totient_even hm'3
    rw [hu, hv] at h
    have h4 : 4 ∣ 2 * (p ^ k * m') := (Dvd.intro (u * v) (by ring)).trans h
    rcases hm with ⟨r, hr⟩
    omega

/-- Erdős #828, textbook variant: `φ n ∣ n` iff `n ≤ 1` or `n = 2^a·3^b` with `a > 0`. -/
theorem phi_dvd_self_iff_pow2_pow3 {n : ℕ} :
    φ n ∣ n ↔ n ≤ 1 ∨ ∃ᵉ (a > 0) (b), n = 2 ^ a * 3 ^ b := by
  constructor
  · intro h
    rcases le_or_gt n 1 with hn | hn
    · exact Or.inl hn
    right
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · -- `n` odd and `n ≥ 3`: `φ n` is even, so `2 ∣ n`.
      exfalso
      rw [pow_zero, one_mul] at h hn
      have h2 : 2 ∣ m := (even_iff_two_dvd.mp (Nat.totient_even (by
        rcases hm with ⟨r, hr⟩
        omega))).trans h
      rcases hm with ⟨r, hr⟩
      omega
    · refine ⟨a, ha, ?_⟩
      have hcop : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hm)
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two] at h
      have h' : 2 ^ c * φ m ∣ 2 ^ c * (2 * m) := by
        rw [show 2 ^ c * (2 * m) = 2 ^ (c + 1) * m by ring]
        simpa using h
      obtain ⟨b, rfl⟩ :=
        eq_three_pow_of_totient_dvd_two_mul hm (Nat.dvd_of_mul_dvd_mul_left (by positivity) h')
      exact ⟨b, rfl⟩
  · rintro (hn | ⟨a, ha, b, rfl⟩)
    · interval_cases n <;> simp
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      have hcop : Nat.Coprime (2 ^ (c + 1)) (3 ^ b) := Nat.Coprime.pow _ _ (by norm_num)
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ Nat.prime_two]
      rcases b with _ | b
      · rw [pow_zero, Nat.totient_one]
        exact ⟨2, by ring⟩
      · rw [Nat.totient_prime_pow_succ Nat.prime_three]
        exact ⟨3, by ring⟩

end ErdosSwarm.Erdos828
