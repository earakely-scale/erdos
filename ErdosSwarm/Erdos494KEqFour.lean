import ErdosSwarm.Erdos494KEqThree

/-!
# Erdős #494: Selfridge–Straus for `k = 4`

FC `Erdos494.erdos_494.variants.k_eq_4_card_gt_12` (category `research solved`, Selfridge–Straus
[SeSt58]): if `|A| = |B| = n > 12` and the finite sets `A, B ⊆ ℂ` have the same multiset of
`4`-subset sums, then `A = B`.

As for `k = 3`, the accepted `k`-sum module reduces this to `M_4(n, t) ≠ 0` for every `t ≥ 1`
(`KEqThree.eq_of_coeffM_ne_zero`).

* **The coefficient** (`coeffM_four`):
  `M_4(n, t) = 4n³ - 6n²(2ᵗ + 2) + 6n·2ᵗ + 8n(3ᵗ + 1) - 6·4ᵗ = 2(n G - 3·4ᵗ)` with
  `G = 2n² - 3(2ᵗ + 2)n + R` and `R = 3·2ᵗ + 4·3ᵗ + 4`.
* **Two-adic step.** If `M_4 = 0` then `n G = 3·4ᵗ`, so `n` and `G` both divide `3·2^(2t)`.
  A divisor `x` of `3·2^m` with `x > 3·2ʲ` is divisible by `2^(j+1)` (`two_pow_dvd_of_dvd`).
  If `n > 24` then `16 ∣ n`, so `32 ∣ G - R`; and `32 ∤ R` (`R_mod`), so `G ≤ 48`.
* **Sizes.** If `n ≤ 24` then `3·4ᵗ ≤ 24(1156 + 3·2ᵗ + 4·3ᵗ)`, so `t ≤ 14`. If `n > 24` and
  `G ≤ 48`, then either `2n ≥ 3·2ᵗ + 6` and `4·3ᵗ ≤ 44`, or `4ᵗ ≤ 16n ≤ 24·2ᵗ + 40`; both give
  `t ≤ 4`, and `n ≤ 3·4ᵗ ≤ 768`.
* **Finite check** (`small_solutions_le_24`, `small_solutions_t_le_4`): the kernel finds the zeros
  only at `n ∈ {1, 2, 3, 4, 8, 12}`; for example `M_4(12, 6) = 0` and `M_4(8, 7) = 0`.
-/

namespace ErdosSwarm.Erdos494.KEqFour

open Finset ErdosSwarm.Erdos494.PrimeDivisor ErdosSwarm.Erdos494.KEqThree

/-- `M_4(n, t) = 4n³ - 6n²(2ᵗ + 2) + 6n·2ᵗ + 8n(3ᵗ + 1) - 6·4ᵗ`. -/
theorem coeffM_four (n t : ℕ) :
    coeffM n t 4 = 4 * (n : ℤ) ^ 3 - 6 * (n : ℤ) ^ 2 * (2 ^ t + 2) + 6 * n * 2 ^ t +
      8 * n * (3 ^ t + 1) - 6 * 4 ^ t := by
  rw [coeffM]
  have hc2 : ((n.choose 2 : ℕ) : ℤ) * 2 = n * ((n : ℤ) - 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 2
    rcases n with _ | _ | n
    · simp
    · simp
    · simp [Nat.descFactorial, Nat.factorial] at h
      have := congrArg (fun x : ℕ => (x : ℤ)) h
      push_cast at this ⊢
      linear_combination -this
  have hc3 : ((n.choose 3 : ℕ) : ℤ) * 6 = n * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    rcases n with _ | _ | _ | n
    · simp
    · simp [Nat.choose]
    · simp [Nat.choose]
    · simp [Nat.descFactorial, Nat.factorial] at h
      have := congrArg (fun x : ℕ => (x : ℤ)) h
      push_cast at this ⊢
      linear_combination -this
  simp [Finset.sum_range_succ, coeffM_zero, coeffM_one, coeffM_two, coeffM_three,
    Nat.descFactorial, Nat.factorial]
  linear_combination hc3 - 3 * (2 : ℤ) ^ t * hc2

/-- A divisor of `3·2^m` above `3·2ʲ` is divisible by `2^(j+1)`. -/
theorem two_pow_dvd_of_dvd {x m j : ℕ} (h : x ∣ 3 * 2 ^ m) (hx : 3 * 2 ^ j < x) :
    2 ^ (j + 1) ∣ x := by
  obtain ⟨y, z, hy, hz, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hz
  have hy3 : y ≤ 3 := Nat.le_of_dvd (by norm_num) hy
  have hja : j < a := by
    by_contra hle
    have : 2 ^ a ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : y * 2 ^ a ≤ 3 * 2 ^ j := Nat.mul_le_mul hy3 this
    omega
  exact Dvd.dvd.mul_left (pow_dvd_pow 2 hja) y

/-- `3ᵘ ≡ 1` or `3 (mod 8)`. -/
theorem three_pow_mod_eight (u : ℕ) : 3 ^ u % 8 = 1 ∨ 3 ^ u % 8 = 3 := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

/-- `32 ∤ 3·2ᵗ + 4·3ᵗ + 4` for `t ≥ 1`. -/
theorem R_mod {t : ℕ} (ht : 1 ≤ t) : (3 * 2 ^ t + 4 * 3 ^ t + 4) % 32 ≠ 0 := by
  rcases lt_or_ge t 5 with h5 | h5
  · interval_cases t <;> norm_num
  · obtain ⟨k, hk⟩ : 32 ∣ 2 ^ t := by
      have : 2 ^ 5 ∣ 2 ^ t := pow_dvd_pow 2 h5
      simpa using this
    have := three_pow_mod_eight t
    omega

/-- Finite check for `n ≤ 24`, `t ≤ 14`. -/
theorem small_solutions_le_24 :
    ∀ t < 15, ∀ n < 25,
      n * (2 * n ^ 2 + 3 * 2 ^ t + 4 * 3 ^ t + 4) = 3 * 4 ^ t + 3 * (2 ^ t + 2) * n ^ 2 →
        n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 ∨ n = 12 := by
  decide +kernel

/-- Finite check for `t ≤ 4`, `n ≤ 768`. -/
theorem small_solutions_t_le_4 :
    ∀ t < 5, ∀ n < 769,
      n * (2 * n ^ 2 + 3 * 2 ^ t + 4 * 3 ^ t + 4) = 3 * 4 ^ t + 3 * (2 ^ t + 2) * n ^ 2 →
        n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 ∨ n = 12 := by
  decide +kernel

/-- `4ᵗ > 8(1156 + 3·2ᵗ + 4·3ᵗ)` for `t ≥ 15`. -/
theorem exp_gap (t : ℕ) (ht : 15 ≤ t) :
    8 * (1156 + 3 * 2 ^ t + 4 * 3 ^ t) < 4 ^ t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 15 := ⟨t - 15, by omega⟩
  have h2 : 2 ^ s ≤ 4 ^ s := Nat.pow_le_pow_left (by norm_num) s
  have h3 : 3 ^ s ≤ 4 ^ s := Nat.pow_le_pow_left (by norm_num) s
  have h1 : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_add, pow_add, pow_add]
  norm_num
  omega

/-- The zeros of `M_4(n, t)` with `t ≥ 1` are at `n ∈ {1, 2, 3, 4, 8, 12}`. -/
theorem solutions {n t : ℕ} (ht : 1 ≤ t) (h0 : coeffM n t 4 = 0) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 ∨ n = 12 := by
  rw [coeffM_four] at h0
  have h2 : (n : ℤ) * (2 * n ^ 2 - 3 * (2 ^ t + 2) * n + (3 * 2 ^ t + 4 * 3 ^ t + 4)) - 3 * 4 ^ t = 0 := by
    have h2' : (2 : ℤ) * ((n : ℤ) * (2 * n ^ 2 - 3 * (2 ^ t + 2) * n + (3 * 2 ^ t + 4 * 3 ^ t + 4)) -
        3 * 4 ^ t) = 0 := by linear_combination h0
    exact (mul_eq_zero.1 h2').resolve_left two_ne_zero
  -- the natural-number form of `M_4 = 0`
  have hnat : n * (2 * n ^ 2 + 3 * 2 ^ t + 4 * 3 ^ t + 4) = 3 * 4 ^ t + 3 * (2 ^ t + 2) * n ^ 2 := by
    have : ((n * (2 * n ^ 2 + 3 * 2 ^ t + 4 * 3 ^ t + 4) : ℕ) : ℤ) =
        ((3 * 4 ^ t + 3 * (2 ^ t + 2) * n ^ 2 : ℕ) : ℤ) := by
      push_cast
      linear_combination h2
    exact_mod_cast this
  set G : ℤ := 2 * (n : ℤ) ^ 2 - 3 * (2 ^ t + 2) * n + (3 * 2 ^ t + 4 * 3 ^ t + 4) with hG
  have hnG : (n : ℤ) * G = 3 * 4 ^ t := by
    rw [hG]; linear_combination h2
  have h4pos : (0 : ℤ) < 3 * 4 ^ t := by positivity
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hnG
    · exact h
  have hGpos : 0 < G := by
    by_contra hle
    have : (n : ℤ) * G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hle)
    linarith
  -- `n` and `G` divide `3·2^(2t)`
  have h4 : (4 : ℕ) ^ t = 2 ^ (2 * t) := by rw [pow_mul]; norm_num
  obtain ⟨g, hg⟩ : ∃ g : ℕ, G = g := ⟨G.toNat, (Int.toNat_of_nonneg hGpos.le).symm⟩
  have hng : n * g = 3 * 2 ^ (2 * t) := by
    rw [← h4]
    have : ((n * g : ℕ) : ℤ) = ((3 * 4 ^ t : ℕ) : ℤ) := by push_cast; rw [← hg, hnG]
    exact_mod_cast this
  have hn_dvd : n ∣ 3 * 2 ^ (2 * t) := Dvd.intro g hng
  have hg_dvd : g ∣ 3 * 2 ^ (2 * t) := Dvd.intro_left n hng
  have hn_le : n ≤ 3 * 4 ^ t := by rw [h4]; exact Nat.le_of_dvd (by positivity) hn_dvd
  have hR0 : (0 : ℤ) ≤ 3 * ((2 : ℤ) ^ t + 2) * n := by positivity
  rcases le_or_gt n 24 with h24 | h24
  · -- `n ≤ 24` gives `t ≤ 14`
    have hn24 : (n : ℤ) ≤ 24 := by exact_mod_cast h24
    have hn0' : (0 : ℤ) ≤ n := by positivity
    have hsq : (n : ℤ) ^ 2 ≤ 24 ^ 2 := by nlinarith
    have hGle : G ≤ 1156 + 3 * 2 ^ t + 4 * 3 ^ t := by rw [hG]; linarith
    have hnG' : (n : ℤ) * G ≤ 24 * G := by nlinarith
    have ht14 : t < 15 := by
      by_contra hlt
      have hgap := exp_gap t (by omega)
      have : ((8 * (1156 + 3 * 2 ^ t + 4 * 3 ^ t) : ℕ) : ℤ) < ((4 ^ t : ℕ) : ℤ) := by
        exact_mod_cast hgap
      push_cast at this
      linarith
    exact small_solutions_le_24 t ht14 n (by omega) hnat
  · -- `n > 24`: `16 ∣ n`, hence `G ≤ 48`, hence `t ≤ 4`
    have h16 : 2 ^ 4 ∣ n := two_pow_dvd_of_dvd hn_dvd (j := 3) (by norm_num; omega)
    obtain ⟨c, hc⟩ := h16
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hG48 : G ≤ 48 := by
      by_contra hlt
      have hlt := not_le.1 hlt
      have hg48 : 3 * 2 ^ 4 < g := by
        have : (48 : ℤ) < g := hg ▸ hlt
        norm_num; exact_mod_cast this
      obtain ⟨e, he⟩ := two_pow_dvd_of_dvd hg_dvd hg48
      -- `32 ∣ R`
      have hRdvd : ((3 * 2 ^ (s + 1) + 4 * 3 ^ (s + 1) + 4 : ℕ) : ℤ) =
          32 * ((e : ℤ) - (16 * (c : ℤ) ^ 2 - 3 * c * (2 ^ s + 1))) := by
        have hgz : (g : ℤ) = 2 ^ (4 + 1) * e := by exact_mod_cast he
        have hcz : (n : ℤ) = 2 ^ 4 * c := by exact_mod_cast hc
        push_cast
        linear_combination -hG + hg + hgz - (2 * ((n : ℤ) + 16 * c) - 6 * (2 ^ s + 1)) * hcz
      have hR := R_mod (t := s + 1) (by omega)
      have : (32 : ℤ) ∣ ((3 * 2 ^ (s + 1) + 4 * 3 ^ (s + 1) + 4 : ℕ) : ℤ) := ⟨_, hRdvd⟩
      have : (32 : ℕ) ∣ 3 * 2 ^ (s + 1) + 4 * 3 ^ (s + 1) + 4 := by exact_mod_cast this
      omega
    have ht4 : s + 1 < 5 := by
      have hX : (0 : ℤ) < 2 ^ (s + 1) := by positivity
      have hY : (0 : ℤ) < 3 ^ (s + 1) := by positivity
      have hn0' : (0 : ℤ) ≤ n := by positivity
      have h4X : (4 : ℤ) ^ (s + 1) = (2 ^ (s + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rcases le_or_gt (3 * (2 : ℤ) ^ (s + 1) + 6) (2 * n) with hbig | hsmall
      · -- `G ≥ R`, so `4·3ᵗ ≤ 44`
        have hprod : 0 ≤ (n : ℤ) * (2 * n - 3 * 2 ^ (s + 1) - 6) :=
          mul_nonneg hn0' (by linarith)
        have hGR : 3 * 2 ^ (s + 1) + 4 * 3 ^ (s + 1) + 4 ≤ G := by
          rw [hG]; linear_combination hprod
        have h3 : (3 : ℤ) ^ (s + 1) ≤ 11 := by linarith
        by_contra hlt
        have : (3 : ℕ) ^ 5 ≤ 3 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : ((3 ^ 5 : ℕ) : ℤ) ≤ ((3 ^ (s + 1) : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at this
        linarith
      · -- `4ᵗ ≤ 16 n ≤ 24·2ᵗ + 40`
        have hnG48 : (n : ℤ) * G ≤ n * 48 := mul_le_mul_of_nonneg_left hG48 hn0'
        have h16n : (4 : ℤ) ^ (s + 1) ≤ 16 * n := by linarith
        by_contra hlt
        have h32 : (2 : ℕ) ^ 5 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h32' : ((2 ^ 5 : ℕ) : ℤ) ≤ ((2 ^ (s + 1) : ℕ) : ℤ) := by exact_mod_cast h32
        push_cast at h32'
        have hsq : 32 * (2 : ℤ) ^ (s + 1) ≤ ((2 : ℤ) ^ (s + 1)) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right h32' hX.le
        linarith
    have hn768 : n < 769 := by
      have : 4 ^ (s + 1) ≤ 4 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact small_solutions_t_le_4 (s + 1) ht4 n hn768 hnat

/-- `M_4(n, t) ≠ 0` for `t ≥ 1` unless `n ∈ {1, 2, 3, 4, 8, 12}`. -/
theorem coeffM_four_ne_zero {n t : ℕ} (hn : n ∉ ({1, 2, 3, 4, 8, 12} : Finset ℕ))
    (ht : 1 ≤ t) : coeffM n t 4 ≠ 0 := by
  intro h0
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rcases solutions ht h0 with h | h | h | h | h | h <;> omega

/-- **Selfridge–Straus, `k = 4`**: sets of size `n > 12` are determined by their multisets of
`4`-sums. -/
theorem k_eq_4_card_gt_12 : ∀ card > 12, Erdos494.Erdos494Unique 4 card :=
  fun _ hn _ _ hA hB h =>
    eq_of_coeffM_ne_zero (fun _ ht => coeffM_four_ne_zero (by simp; omega) ht) hA hB h

end ErdosSwarm.Erdos494.KEqFour
