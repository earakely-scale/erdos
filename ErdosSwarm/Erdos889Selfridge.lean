import FormalConjectures.ErdosProblems.«889»

/-!
# Erdős #889: `v₀(n) > 1` for all `n ∉ {0, 1, 2, 3, 4, 7, 8, 16}` (Erdős–Selfridge)

FC's `Erdos889.v n k` counts the prime factors of `n + k` that divide none of
`n, n + 1, …, n + k - 1`, and `v₀ n = ⨆ k, v n k`. This file proves FC's solved variant
`erdos_889.variants.v0_gt_1` [ErSe67]. Only `k ∈ {0, 1, 2}` are needed.

* `k = 0`: `v n 0` is the number of prime factors of `n`.
* `k = 1`: every prime factor of `n + 1` is new, because `n` and `n + 1` are coprime.
* `k = 2`: every odd prime factor of `n + 2` is new.

So if `v n k ≤ 1` for `k ≤ 2`, then `n` and `n + 1` are prime powers (one of them a power
of two), and `n + 2` has at most one odd prime factor. Then `n` or `n + 1` equals `2 ^ a`.
The parity of `a` puts a factor `3` into `n`, `n + 1`, `n + 2` or `(n + 2) / 2`, so that
number is a power of `3`. Two elementary exponential equations finish the case analysis:
`2 ^ m + 1 = 3 ^ c` forces `m ∈ {1, 3}` (work mod 80), and `3 ^ b + 1 = 2 ^ a` forces
`a ≤ 2` (work mod 8). The cases that remain are exactly `n ∈ {0, 1, 2, 3, 4, 7, 8, 16}`.
-/

namespace ErdosSwarm.Erdos889

open Finset

/-- `3 ^ c mod 80` is one of `1, 3, 9, 27`, because `3 ^ 4 = 81 ≡ 1`. -/
theorem three_pow_mod_eighty (c : ℕ) :
    3 ^ c % 80 = 1 ∨ 3 ^ c % 80 = 3 ∨ 3 ^ c % 80 = 9 ∨ 3 ^ c % 80 = 27 := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ]; omega

/-- `3 ^ b mod 8` is `1` or `3`. -/
theorem three_pow_mod_eight (b : ℕ) : 3 ^ b % 8 = 1 ∨ 3 ^ b % 8 = 3 := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ]; omega

/-- `2 ^ a mod 3` is `1` for even `a` and `2` for odd `a`. -/
theorem two_pow_mod_three (a : ℕ) :
    (2 ^ a % 3 = 1 ∧ a % 2 = 0) ∨ (2 ^ a % 3 = 2 ∧ a % 2 = 1) := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ]; omega

/-- `2 ^ m + 1 = 3 ^ c` only for `m = 1` and `m = 3`. -/
theorem two_pow_add_one_eq_three_pow {m c : ℕ} (h : 2 ^ m + 1 = 3 ^ c) : m = 1 ∨ m = 3 := by
  have hc := three_pow_mod_eighty c
  rcases (show m ≤ 3 ∨ 4 ≤ m by omega) with hle | hge
  · interval_cases m <;> simp at h <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
    rw [pow_add] at h
    norm_num at h
    have h5 : 5 ∣ 2 ^ k := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5
    omega

/-- `3 ^ b + 1 = 2 ^ a` forces `a ≤ 2`. -/
theorem le_two_of_three_pow_add_one_eq {a b : ℕ} (h : 3 ^ b + 1 = 2 ^ a) : a ≤ 2 := by
  by_contra ha
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
  rw [pow_add] at h
  norm_num at h
  have := three_pow_mod_eight b
  omega

/-- A nonzero number whose prime factors all equal `p` is a power of `p`. -/
theorem exists_eq_pow_of_forall {m p : ℕ} (hm : m ≠ 0)
    (h : ∀ q, q.Prime → q ∣ m → q = p) : ∃ a, m = p ^ a :=
  ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hm fun hq hd => h _ hq hd⟩

/-- An upper bound for `v₀ n` by one value `v n k`. -/
theorem le_v₀ (n k : ℕ) : (Erdos889.v n k : ℕ∞) ≤ Erdos889.v₀ n :=
  le_iSup (fun k => (Erdos889.v n k : ℕ∞)) k

/-- If `v n 0 ≤ 1`, then any two prime factors of `n` are equal. -/
theorem eq_of_v_zero_le {n : ℕ} (hv : Erdos889.v n 0 ≤ 1) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpn : p ∣ n) (hqn : q ∣ n) (hn : n ≠ 0) : p = q := by
  refine Finset.card_le_one.1 hv p ?_ q ?_ <;>
    simp [Nat.mem_primeFactors, *]

/-- If `v n 1 ≤ 1`, then any two prime factors of `n + 1` are equal. -/
theorem eq_of_v_one_le {n : ℕ} (hv : Erdos889.v n 1 ≤ 1) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpn : p ∣ n + 1) (hqn : q ∣ n + 1) : p = q := by
  have new : ∀ r, r.Prime → r ∣ n + 1 →
      r ∈ (n + 1).primeFactors.filter (fun p => ∀ i ∈ range 1, ¬ p ∣ n + i) := by
    intro r hr hrn
    refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hr, hrn, by omega⟩, ?_⟩
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    intro hrd
    have : r ∣ 1 := (Nat.dvd_add_right (by simpa using hrd)).1 hrn
    exact hr.one_lt.ne' (Nat.dvd_one.1 this)
  exact Finset.card_le_one.1 hv p (new p hp hpn) q (new q hq hqn)

/-- If `v n 2 ≤ 1`, then any two odd prime factors of `n + 2` are equal. -/
theorem eq_of_v_two_le {n : ℕ} (hv : Erdos889.v n 2 ≤ 1) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpn : p ∣ n + 2) (hqn : q ∣ n + 2) :
    p = q := by
  have new : ∀ r, r.Prime → r ≠ 2 → r ∣ n + 2 →
      r ∈ (n + 2).primeFactors.filter (fun p => ∀ i ∈ range 2, ¬ p ∣ n + i) := by
    intro r hr hr2 hrn
    refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hr, hrn, by omega⟩, ?_⟩
    intro i hi hrd
    have hi2 : i < 2 := by simpa using hi
    interval_cases i
    · have : r ∣ 2 := (Nat.dvd_add_right (by simpa using hrd)).1 hrn
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 this)
    · have : r ∣ 1 := (Nat.dvd_add_right hrd).1 (by simpa [add_assoc] using hrn)
      exact hr.one_lt.ne' (Nat.dvd_one.1 this)
  exact Finset.card_le_one.1 hv p (new p hp hp2 hpn) q (new q hq hq2 hqn)

/-- The case analysis: if `v n k ≤ 1` for `k = 0, 1, 2`, then `n` is one of the eight
exceptions. -/
theorem mem_exceptions_of_v_le {n : ℕ} (h0 : Erdos889.v n 0 ≤ 1) (h1 : Erdos889.v n 1 ≤ 1)
    (h2 : Erdos889.v n 2 ≤ 1) : n ∈ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have three : Nat.Prime 3 := Nat.prime_three
  rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- `n` even: `n = 2 ^ a`
    rcases Nat.eq_zero_or_pos n with hn | hn
    · omega
    obtain ⟨a, ha⟩ := exists_eq_pow_of_forall (p := 2) hn.ne' fun q hq hqn =>
      eq_of_v_zero_le h0 hq Nat.prime_two hqn ⟨j, by omega⟩ hn.ne'
    rcases two_pow_mod_three a with ⟨hmod, hpar⟩ | ⟨hmod, hpar⟩
    · -- `a` even, `a = 2 i` with `i ≥ 1`: `(n + 2) / 2 = 2 ^ (2 i - 1) + 1` is a power of 3
      obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h; simp at ha; omega
        · omega⟩
      have hM : 2 ^ (i + 1) + 2 = 2 * (2 ^ i + 1) := by rw [pow_succ]; ring
      have hipar : i % 2 = 1 := by omega
      have h3M : 3 ∣ 2 ^ i + 1 := by
        rcases two_pow_mod_three i with ⟨_, _⟩ | ⟨h', _⟩
        · omega
        · omega
      have hMod : (2 ^ i + 1) % 2 = 1 := by
        have : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
        omega
      obtain ⟨c, hc⟩ := exists_eq_pow_of_forall (p := 3) (m := 2 ^ i + 1) (by omega)
        fun q hq hqM => by
          have hq2 : q ≠ 2 := by
            rintro rfl
            omega
          exact eq_of_v_two_le h2 hq three hq2 (by norm_num)
            (by rw [ha, hM]; exact Dvd.dvd.mul_left hqM 2)
            (by rw [ha, hM]; exact Dvd.dvd.mul_left h3M 2)
      rcases two_pow_add_one_eq_three_pow hc with h | h <;> subst h <;> simp at ha <;> omega
    · -- `a` odd: `n + 1 = 2 ^ a + 1` is a power of 3
      have h3 : 3 ∣ n + 1 := by omega
      obtain ⟨b, hb⟩ := exists_eq_pow_of_forall (p := 3) (m := n + 1) (by omega)
        fun q hq hqn => eq_of_v_one_le h1 hq three hqn h3
      rw [ha] at hb
      rcases two_pow_add_one_eq_three_pow hb with h | h <;> subst h <;> simp at ha <;> omega
  · -- `n` odd: `n + 1 = 2 ^ a`
    obtain ⟨a, ha⟩ := exists_eq_pow_of_forall (p := 2) (m := n + 1) (by omega)
      fun q hq hqn => eq_of_v_one_le h1 hq Nat.prime_two hqn ⟨j + 1, by omega⟩
    rcases two_pow_mod_three a with ⟨hmod, hpar⟩ | ⟨hmod, hpar⟩
    · -- `a` even: `3 ∣ n`, so `n = 3 ^ b` and `3 ^ b + 1 = 2 ^ a`
      have h3 : 3 ∣ n := by omega
      obtain ⟨b, hb⟩ := exists_eq_pow_of_forall (p := 3) (m := n) (by omega)
        fun q hq hqn => eq_of_v_zero_le h0 hq three hqn h3 (by omega)
      have := le_two_of_three_pow_add_one_eq (a := a) (b := b) (by rw [← hb, ha])
      interval_cases a <;> simp at ha <;> omega
    · -- `a` odd: `n + 2 = 2 ^ a + 1` is a power of 3
      have h3 : 3 ∣ n + 2 := by omega
      obtain ⟨c, hc⟩ := exists_eq_pow_of_forall (p := 3) (m := n + 2) (by omega)
        fun q hq hqn => by
          have hq2 : q ≠ 2 := by
            rintro rfl
            omega
          exact eq_of_v_two_le h2 hq three hq2 (by norm_num) hqn h3
      have hc' : 2 ^ a + 1 = 3 ^ c := by omega
      rcases two_pow_add_one_eq_three_pow hc' with h | h <;> subst h <;> simp at ha <;> omega

/-- **Erdős–Selfridge** [ErSe67]: `v₀(n) > 1` for every `n ∉ {0, 1, 2, 3, 4, 7, 8, 16}`.
This is FC's `erdos_889.variants.v0_gt_1`. -/
theorem v0_gt_1 :
    ∀ n : ℕ, n ∉ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ) → 1 < Erdos889.v₀ n := by
  intro n hn
  by_contra hle
  push Not at hle
  have hk : ∀ k, Erdos889.v n k ≤ 1 := fun k => by
    have := (le_v₀ n k).trans hle
    exact_mod_cast this
  exact hn (mem_exceptions_of_v_le (hk 0) (hk 1) (hk 2))

end ErdosSwarm.Erdos889
