import ErdosSwarm.Erdos494PrimeDivisor

/-!
# Erdős #494: Selfridge–Straus for `k = 3`

FC `Erdos494.erdos_494.variants.k_eq_3_card_gt_6` (category `research solved`, Selfridge–Straus
[SeSt58]): if `|A| = |B| = n > 6` with `n ≠ 27` and `n ≠ 486`, and the finite sets `A, B ⊆ ℂ` have
the same multiset of `3`-subset sums, then `A = B`.

The accepted `k`-sum module (`ErdosSwarm.Erdos494.PrimeDivisor`) shows that once the power sums
below `t ≥ 1` agree, `k! Δ_k = M_k(n, t) D`, where `Δ_k` is the difference of the `t`-th power sums
of the `k`-sums and `D = p_t(A) - p_t(B)` (`factorial_mul_delta`). So `A` is determined by its
`k`-sums as soon as `M_k(n, t) ≠ 0` for all `t ≥ 1` (`eq_of_coeffM_ne_zero`).

* **The coefficient** (`coeffM_three`): `M_3(n, t) = 3n² - 3n(2ᵗ + 1) + 2·3ᵗ`.
* **Its zeros.** Write `t = s + 1`. `M_3 = 0` means `n² + 2·3ˢ = n(2ˢ⁺¹ + 1)`, that is
  `n m = 2·3ˢ` and `n + m = 2ˢ⁺¹ + 1` with `m = 2ˢ⁺¹ + 1 - n`. So `{n, m} = {3ᵃ, 2·3ᵇ}` with
  `a + b = s` and `3ᵃ + 2·3ᵇ = 2ˢ⁺¹ + 1`.
* **Lifting the exponent** (`three_pow_le_of_dvd`). With `j = min a b`, `3ʲ ∣ 2ᵗ + 1`. Then `t` is
  odd and `v₃(2ᵗ + 1) = 1 + v₃(t)` (`padicValNat.pow_add_pow`), so `3ʲ ≤ 3t`. The larger power
  `3^(s - j)` is at most `2ᵗ + 1`, so `3ˢ ≤ 3t(2ᵗ + 1)`, which forces `s ≤ 10` (`s_le_ten`).
* **Finite check.** For `s ≤ 10` and `n ≤ 2ˢ⁺¹ + 1` the kernel finds only
  `n ∈ {1, 2, 3, 6, 27, 486}` (`small_solutions`). For example `27 + 6 = 2⁵ + 1` and
  `27·486 = 2·3⁸`, `27 + 486 = 2⁹ + 1`.
-/

namespace ErdosSwarm.Erdos494.KEqThree

open Finset ErdosSwarm.Erdos494.PrimeDivisor

/-- If `M_k(n, t) ≠ 0` for every `t ≥ 1`, then sets of size `n` are determined by their `k`-sums. -/
theorem eq_of_coeffM_ne_zero {k n : ℕ} (hM : ∀ t, 1 ≤ t → coeffM n t k ≠ 0) {A B : Finset ℂ}
    (hA : A.card = n) (hB : B.card = n)
    (h : Erdos494.sumMultiset A k = Erdos494.sumMultiset B k) : A = B := by
  apply ErdosSwarm.Erdos494.eq_of_psum_eq
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [ErdosSwarm.Erdos494.psum, hA, hB]
    · have key := factorial_mul_delta hA hB ht ih k
      rw [S_eq_of_sumMultiset_eq h t, sub_self, mul_zero] at key
      have hM' : (coeffM n t k : ℂ) ≠ 0 := by exact_mod_cast hM t ht
      exact sub_eq_zero.1 ((mul_eq_zero.1 key.symm).resolve_left hM')

theorem coeffM_zero (n t : ℕ) : coeffM n t 0 = 0 := by
  rw [coeffM]

theorem coeffM_one (n t : ℕ) : coeffM n t 1 = 1 := by
  rw [coeffM]
  simp [coeffM_zero]

theorem coeffM_two (n t : ℕ) : coeffM n t 2 = 2 * n - 2 ^ t := by
  rw [coeffM]
  simp [Finset.sum_range_succ, coeffM_zero, coeffM_one]
  ring

/-- `M_3(n, t) = 3n² - 3n(2ᵗ + 1) + 2·3ᵗ`. -/
theorem coeffM_three (n t : ℕ) :
    coeffM n t 3 = 3 * (n : ℤ) ^ 2 - 3 * n * (2 ^ t + 1) + 2 * 3 ^ t := by
  rw [coeffM]
  have hc : ((n.choose 2 : ℕ) : ℤ) * 2 = n * ((n : ℤ) - 1) := by
    have hnat : n.choose 2 * 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    rcases n with _ | n
    · simp
    · have := congrArg (fun x : ℕ => (x : ℤ)) hnat
      simp only [Nat.add_sub_cancel] at this
      push_cast at this ⊢
      linear_combination this
  simp [Finset.sum_range_succ, coeffM_zero, coeffM_one, coeffM_two, Nat.descFactorial]
  linear_combination hc

/-- Lifting the exponent at `3`: if `3ʲ ∣ 2ᵗ + 1` with `t ≥ 1`, then `3ʲ ≤ 3t`. -/
theorem three_pow_le_of_dvd {j t : ℕ} (ht : 1 ≤ t) (h : 3 ^ j ∣ 2 ^ t + 1) : 3 ^ j ≤ 3 * t := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp; omega
  have h3 : 3 ∣ 2 ^ t + 1 := (dvd_pow_self 3 hj.ne').trans h
  have hodd : Odd t := by
    by_contra hev
    obtain ⟨u, rfl⟩ := Nat.not_odd_iff_even.1 hev
    have : (2 ^ (u + u) + 1) % 3 = 2 := by
      rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    omega
  have := Fact.mk Nat.prime_three
  have hv : padicValNat 3 (2 ^ t + 1 ^ t) = padicValNat 3 (2 + 1) + padicValNat 3 t :=
    padicValNat.pow_add_pow (p := 3) (by decide) (by norm_num) (by norm_num) hodd
  rw [one_pow] at hv
  have hle : j ≤ padicValNat 3 (2 ^ t + 1) :=
    (padicValNat_dvd_iff_le (by positivity)).1 h
  have h33 : padicValNat 3 (2 + 1) = 1 := by simp
  rw [hv, h33] at hle
  have hdvd : 3 ^ padicValNat 3 t ∣ t := pow_padicValNat_dvd
  have hle2 : 3 ^ padicValNat 3 t ≤ t := Nat.le_of_dvd (by omega) hdvd
  calc 3 ^ j ≤ 3 ^ (1 + padicValNat 3 t) := Nat.pow_le_pow_right (by norm_num) hle
    _ = 3 * 3 ^ padicValNat 3 t := by rw [pow_add, pow_one]
    _ ≤ 3 * t := by omega

/-- `3ˢ > 3(s + 1)(2ˢ⁺¹ + 1)` for `s ≥ 11`. -/
theorem exp_gap (s : ℕ) (hs : 11 ≤ s) : 3 * (s + 1) * (2 ^ (s + 1) + 1) < 3 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have h2 : 0 < 2 ^ (s + 1) := by positivity
    rw [pow_succ 3 s, pow_succ 2 (s + 1)]
    nlinarith

/-- If `3ᵃ + 2·3ᵇ = 2^(a + b + 1) + 1`, then `a + b ≤ 10`. -/
theorem s_le_ten {a b : ℕ} (h : 3 ^ a + 2 * 3 ^ b = 2 ^ (a + b + 1) + 1) : a + b ≤ 10 := by
  obtain ⟨t, ht⟩ : ∃ t, t = a + b + 1 := ⟨_, rfl⟩
  rw [← ht] at h
  have hj : 3 ^ min a b ∣ 2 ^ t + 1 := by
    rw [← h]
    exact dvd_add (pow_dvd_pow 3 (min_le_left a b))
      (dvd_mul_of_dvd_right (pow_dvd_pow 3 (min_le_right a b)) 2)
  have hj' := three_pow_le_of_dvd (by omega) hj
  have hmax : 3 ^ max a b ≤ 2 ^ t + 1 := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]; linarith [Nat.zero_le (3 ^ a), Nat.zero_le (3 ^ b)]
    · rw [max_eq_left hab]; linarith [Nat.zero_le (3 ^ a), Nat.zero_le (3 ^ b)]
  have hsplit : 3 ^ (a + b) = 3 ^ min a b * 3 ^ max a b := by
    rw [← pow_add, min_add_max]
  by_contra hs
  have := exp_gap (a + b) (by omega)
  have : 3 ^ (a + b) ≤ 3 * t * (2 ^ t + 1) := by
    rw [hsplit]; exact Nat.mul_le_mul hj' hmax
  rw [ht] at this
  omega

/-- The finite check: for `s ≤ 10` and `n ≤ 2ˢ⁺¹ + 1`, `n² + 2·3ˢ = n(2ˢ⁺¹ + 1)` only for
`n ∈ {1, 2, 3, 6, 27, 486}`. -/
theorem small_solutions :
    ∀ s < 11, ∀ n < 2050, n * n + 2 * 3 ^ s = n * (2 ^ (s + 1) + 1) →
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 ∨ n = 27 ∨ n = 486 := by
  decide +kernel

/-- The zeros of `n² + 2·3ˢ = n(2ˢ⁺¹ + 1)` are `n ∈ {1, 2, 3, 6, 27, 486}`. -/
theorem solutions {n s : ℕ} (h : n * n + 2 * 3 ^ s = n * (2 ^ (s + 1) + 1)) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 ∨ n = 27 ∨ n = 486 := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ (s + 1) + 1 := ⟨_, rfl⟩
  rw [← hN] at h
  have h3s : 0 < 3 ^ s := by positivity
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · simp at h
    · exact h0
  have hnN : n ≤ N := by
    by_contra hlt
    have hlt' : N < n := not_le.1 hlt
    have : n * N < n * n := Nat.mul_lt_mul_of_pos_left hlt' hn0
    omega
  have hprod : n * (N - n) = 2 * 3 ^ s := by
    rw [Nat.mul_sub, ← h]; omega
  -- `{n, N - n} = {3ᵃ, 2·3ᵇ}` with `a + b = s`
  have hs : s ≤ 10 := by
    rcases Nat.even_or_odd n with ⟨c, hc⟩ | hodd
    · -- `n = 2·3ᵃ`, `N - n = 3^(s - a)`
      have hc2 : n = 2 * c := by omega
      have hcm : c * (N - n) = 3 ^ s := by
        have : 2 * (c * (N - n)) = 2 * 3 ^ s := by rw [← hprod, hc2]; ring
        omega
      obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (Dvd.intro _ hcm)
      have hm : N - n = 3 ^ (s - a) := by
        have : 3 ^ a * (N - n) = 3 ^ a * 3 ^ (s - a) := by
          rw [hcm, ← pow_add, Nat.add_sub_cancel' ha]
        exact Nat.eq_of_mul_eq_mul_left (by positivity) this
      have := s_le_ten (a := s - a) (b := a) (by
        rw [Nat.sub_add_cancel ha, ← hN, ← hm, ← hc2]; omega)
      omega
    · -- `n = 3ᵃ`, `N - n = 2·3^(s - a)`
      have hcop : Nat.Coprime n 2 := Nat.coprime_two_right.2 hodd
      have hdvd : n ∣ 3 ^ s :=
        hcop.dvd_of_dvd_mul_left (Dvd.intro _ hprod)
      obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hdvd
      have hm : N - 3 ^ a = 2 * 3 ^ (s - a) := by
        have : 3 ^ a * (N - 3 ^ a) = 3 ^ a * (2 * 3 ^ (s - a)) := by
          rw [hprod, mul_left_comm, ← pow_add, Nat.add_sub_cancel' ha]
        exact Nat.eq_of_mul_eq_mul_left (by positivity) this
      have := s_le_ten (a := a) (b := s - a) (by
        rw [Nat.add_sub_cancel' ha, ← hN, ← hm]; omega)
      omega
  have hN2 : N ≤ 2049 := by
    rw [hN]
    have : 2 ^ (s + 1) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlt : n < 2050 := by omega
  rw [hN] at h
  exact small_solutions s (by omega) n hlt h

/-- `M_3(n, t) ≠ 0` for `t ≥ 1` unless `n ∈ {1, 2, 3, 6, 27, 486}`. -/
theorem coeffM_three_ne_zero {n t : ℕ} (hn : n ∉ ({1, 2, 3, 6, 27, 486} : Finset ℕ))
    (ht : 1 ≤ t) : coeffM n t 3 ≠ 0 := by
  intro h0
  rw [coeffM_three] at h0
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hnat : n * n + 2 * 3 ^ s = n * (2 ^ (s + 1) + 1) := by
    have h3 : (3 : ℤ) * ((n : ℤ) * n + 2 * 3 ^ s - n * (2 ^ (s + 1) + 1)) = 0 := by
      rw [pow_succ (3 : ℤ) s] at h0
      linear_combination h0
    have h4 := (mul_eq_zero.1 h3).resolve_left (by norm_num)
    have : ((n * n + 2 * 3 ^ s : ℕ) : ℤ) = ((n * (2 ^ (s + 1) + 1) : ℕ) : ℤ) := by
      push_cast
      linear_combination h4
    exact_mod_cast this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rcases solutions hnat with h | h | h | h | h | h <;> omega

/-- **Selfridge–Straus, `k = 3`**: sets of size `n > 6`, `n ∉ {27, 486}`, are determined by
their multisets of `3`-sums. -/
theorem k_eq_3_card_gt_6 :
    ∀ card > 6, card ≠ 27 → card ≠ 486 → Erdos494.Erdos494Unique 3 card :=
  fun _ hn h27 h486 _ _ hA hB h =>
    eq_of_coeffM_ne_zero (fun _ ht => coeffM_three_ne_zero (by simp; omega) ht) hA hB h

end ErdosSwarm.Erdos494.KEqThree
