import FormalConjectures.ErdosProblems.«367»
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Erdős Problem 367: three consecutive `2`-full parts beat `n²`

FC's `Erdos367.B r n` is the `r`-full part of `n`. This file proves two `research solved`
statements:

* `erdos_367.variants.k_ge_three_lower`: `∏_{n ≤ m < n+3} B₂(m) ≥ c · n² log n` infinitely often;
* `erdos_367.parts.ii`: `∏_{n ≤ m < n+k} B₂(m) = O(n²)` fails for some `k ≥ 1` (namely `k = 3`).

Construction. In `ℤ√2` put `z_j = (1 + √2)(3 + 2√2)^(2^j) = x + y√2`. Then `x² − 2y² = −1`.
Since `3 + 2√2 = 1 + 2(1 + √2)`, squaring `j` times gives `(3 + 2√2)^(2^j) ≡ 1 (mod 2^(j+1))`,
so `x ≡ 1 (mod 2^(j+1))` and `2^(j+2) ∣ x² − 1`. Take `n = x² − 1`:

* `B₂(n) ≥ 2^(j+2)`, `B₂(n+1) = B₂(x²) ≥ x²` and `B₂(n+2) = B₂(2y²) ≥ y²`, because a powerful
  divisor `d ∣ m` satisfies `d ≤ B₂(m)` (`le_B_of_dvd`);
* so the product is at least `2^(j+2) x² y² = 2^(j+1) · x² · (2y²) ≥ 2^(j+1) n²`;
* the coordinates grow by at most a factor `7` per step, so `n < 49^(2^j)` and
  `log n ≤ 48 · 2^j`. Hence the product is at least `(1/24) n² log n`.
-/

namespace ErdosSwarm.Erdos367

open _root_.Erdos367 Asymptotics Filter

/-- A powerful divisor `d` of `m ≠ 0` (every prime of `d` divides it at least twice) is at most
the `2`-full part `B 2 m`. -/
theorem le_B_of_dvd {d m : ℕ} (hm : m ≠ 0) (hdm : d ∣ m)
    (hd : ∀ p ∈ d.primeFactors, 2 ≤ d.factorization p) : d ≤ B 2 m := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hm (Nat.eq_zero_of_zero_dvd hdm)
  have hle : d.factorization ≤ m.factorization := (Nat.factorization_le_iff_dvd hd0 hm).2 hdm
  calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
        rfl
    _ ≤ ∏ p ∈ d.primeFactors, p ^ m.factorization p := by
        refine Finset.prod_le_prod' fun p hp => ?_
        exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hle p)
    _ ≤ B 2 m := by
        unfold B
        refine Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => ?_) (fun p hp _ => ?_)
        · have h1 := hd p hp
          have h2 := hle p
          simp only [Finset.mem_filter, Finsupp.mem_support_iff]
          constructor <;> omega
        · simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hp
          have hpp : p.Prime := by
            by_contra hnp
            exact hp.1 (Nat.factorization_eq_zero_of_not_prime m hnp)
          exact Nat.one_le_pow _ _ hpp.pos

/-- A nonzero square is powerful. -/
theorem sq_powerful {a : ℕ} (ha : a ≠ 0) :
    ∀ p ∈ (a ^ 2).primeFactors, 2 ≤ (a ^ 2).factorization p := by
  intro p hp
  rw [Nat.primeFactors_pow _ two_ne_zero] at hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have : 1 ≤ a.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd ha
      (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- `2^e` is powerful for `e ≥ 2`. -/
theorem two_pow_powerful {e : ℕ} (he : 2 ≤ e) :
    ∀ p ∈ (2 ^ e).primeFactors, 2 ≤ (2 ^ e).factorization p := by
  intro p hp
  rw [Nat.primeFactors_prime_pow (by omega) Nat.prime_two, Finset.mem_singleton] at hp
  subst hp
  rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  exact he

/-- The product over `[n, n+3)` is `B₂(n) B₂(n+1) B₂(n+2)`. -/
theorem prod_Ico_three (n : ℕ) :
    ∏ m ∈ Finset.Ico n (n + 3), B 2 m = B 2 n * B 2 (n + 1) * B 2 (n + 2) := by
  rw [Finset.prod_Ico_eq_prod_range, show n + 3 - n = 3 by omega]
  simp [Finset.prod_range_succ]

/-- `3 + 2√2 = 1 + 2(1 + √2)`, so `(3 + 2√2)^(2^j) ≡ 1 (mod 2^(j+1))`. -/
theorem two_pow_dvd_unit_pow_sub_one (j : ℕ) :
    (2 : ℤ√2) ^ (j + 1) ∣ (⟨3, 2⟩ : ℤ√2) ^ 2 ^ j - 1 := by
  induction j with
  | zero =>
    refine ⟨⟨1, 1⟩, ?_⟩
    ext <;> simp
  | succ j ih =>
    have h2 : (2 : ℤ√2) ∣ (⟨3, 2⟩ : ℤ√2) ^ 2 ^ j + 1 := by
      have : (2 : ℤ√2) ∣ (⟨3, 2⟩ : ℤ√2) ^ 2 ^ j - 1 :=
        (dvd_pow_self 2 (Nat.succ_ne_zero j)).trans ih
      have h := this.add (dvd_refl (2 : ℤ√2))
      rwa [show (⟨3, 2⟩ : ℤ√2) ^ 2 ^ j - 1 + 2 = (⟨3, 2⟩ : ℤ√2) ^ 2 ^ j + 1 by ring] at h
    have := mul_dvd_mul ih h2
    rwa [← pow_succ, show ((⟨3, 2⟩ : ℤ√2) ^ 2 ^ j - 1) * ((⟨3, 2⟩ : ℤ√2) ^ 2 ^ j + 1) =
      (⟨3, 2⟩ : ℤ√2) ^ 2 ^ (j + 1) - 1 by rw [pow_succ, pow_mul]; ring] at this

/-- The orbit `w t = (1 + √2)(3 + 2√2)^t`: `re² − 2 im² = −1`, both coordinates in `[1, 7^t]`,
and `re ≥ t + 1`. -/
theorem orbit_spec (t : ℕ) :
    let w : ℤ√2 := ⟨1, 1⟩ * ⟨3, 2⟩ ^ t
    w.re * w.re - 2 * w.im * w.im = -1 ∧ 1 ≤ w.im ∧ (t : ℤ) + 1 ≤ w.re ∧
      w.re ≤ 7 ^ t ∧ w.im ≤ 7 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    simp only [pow_succ, ← mul_assoc, Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2 h3 h4 h5 ⊢
    set a := ((⟨1, 1⟩ : ℤ√2) * ⟨3, 2⟩ ^ t).re
    set b := ((⟨1, 1⟩ : ℤ√2) * ⟨3, 2⟩ ^ t).im
    push_cast
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **Engine.** For every `j` there is `n ≥ 2^(j+2)` with `n < 49^(2^j)` and
`2^(j+1) n² ≤ ∏_{n ≤ m < n+3} B₂(m)`. -/
theorem exists_good (j : ℕ) : ∃ n : ℕ, 2 ^ (j + 2) ≤ n ∧ n < 49 ^ 2 ^ j ∧
    2 ^ (j + 1) * n ^ 2 ≤ ∏ m ∈ Finset.Ico n (n + 3), B 2 m := by
  obtain ⟨hnorm, him, hre, hre7, -⟩ := orbit_spec (2 ^ j)
  set w : ℤ√2 := ⟨1, 1⟩ * ⟨3, 2⟩ ^ 2 ^ j with hw
  -- `2^(j+1) ∣ re w − 1`
  have hdvd : (2 : ℤ) ^ (j + 1) ∣ w.re - 1 := by
    have h : (2 : ℤ√2) ^ (j + 1) ∣ w - ⟨1, 1⟩ := by
      have := (two_pow_dvd_unit_pow_sub_one j).mul_left (⟨1, 1⟩ : ℤ√2)
      rwa [mul_sub, mul_one] at this
    have h' : (((2 : ℤ) ^ (j + 1) : ℤ) : ℤ√2) ∣ w - ⟨1, 1⟩ := by
      push_cast
      exact h
    have := ((Zsqrtd.intCast_dvd _ _).1 h').1
    simpa using this
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (le_trans (by positivity) hre)
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ w.im by omega)
  rw [hx, hy] at hnorm
  rw [hx] at hre hre7 hdvd
  have hxy : x ^ 2 + 1 = 2 * y ^ 2 := by
    have : ((x ^ 2 + 1 : ℕ) : ℤ) = ((2 * y ^ 2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hx2 : 2 ^ j + 1 ≤ x := by exact_mod_cast hre
  have hx7 : x ≤ 7 ^ 2 ^ j := by exact_mod_cast hre7
  have hx1 : 1 ≤ x := le_trans (Nat.le_add_left 1 _) hx2
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hxy
  -- `2^(j+2) ∣ x² − 1`
  have hdvd2 : 2 ^ (j + 2) ∣ x ^ 2 - 1 := by
    have h2 : (2 : ℤ) ∣ (x : ℤ) + 1 := by
      have := (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero j)).trans hdvd
      have h := this.add (dvd_refl (2 : ℤ))
      rwa [show (x : ℤ) - 1 + 2 = x + 1 by ring] at h
    have := mul_dvd_mul hdvd h2
    rw [← pow_succ, show ((x : ℤ) - 1) * (x + 1) = (x : ℤ) ^ 2 - 1 by ring] at this
    have hcast : ((x ^ 2 - 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hx1)]
      push_cast
      ring
    rw [← hcast] at this
    exact_mod_cast this
  set n := x ^ 2 - 1 with hn
  have hn1 : n + 1 = x ^ 2 := by have := Nat.one_le_pow 2 x hx1; omega
  have hn2 : n + 2 = 2 * y ^ 2 := by omega
  have hxx : 2 ≤ x := by have := Nat.one_le_two_pow (n := j); omega
  have hnpos : n ≠ 0 := by
    have : 4 ≤ x ^ 2 := by nlinarith
    omega
  have hle : 2 ^ (j + 2) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hnpos) hdvd2
  refine ⟨n, hle, ?_, ?_⟩
  · have : x ^ 2 ≤ (7 ^ 2 ^ j) ^ 2 := Nat.pow_le_pow_left hx7 2
    have h49 : (7 ^ 2 ^ j) ^ 2 = 49 ^ 2 ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    omega
  · have hB0 : 2 ^ (j + 2) ≤ B 2 n := le_B_of_dvd hnpos hdvd2 (two_pow_powerful (by omega))
    have hB1 : x ^ 2 ≤ B 2 (n + 1) := by
      rw [hn1]
      exact le_B_of_dvd (by positivity) dvd_rfl (sq_powerful (by omega))
    have hB2 : y ^ 2 ≤ B 2 (n + 2) := by
      rw [hn2]
      exact le_B_of_dvd (by positivity) (Dvd.intro_left 2 rfl) (sq_powerful hy0)
    rw [prod_Ico_three]
    calc 2 ^ (j + 1) * n ^ 2 ≤ 2 ^ (j + 1) * (x ^ 2 * (2 * y ^ 2)) := by
          apply Nat.mul_le_mul_left
          rw [sq]
          exact Nat.mul_le_mul (by omega) (by omega)
      _ = 2 ^ (j + 2) * x ^ 2 * y ^ 2 := by ring
      _ ≤ B 2 n * B 2 (n + 1) * B 2 (n + 2) := by gcongr

/-- **Erdős #367, `variants.k_ge_three_lower`.** `∏_{n ≤ m < n+3} B₂(m) ≥ (1/24) n² log n`
for infinitely many `n`. -/
theorem k_ge_three_lower : type_of% @_root_.Erdos367.erdos_367.variants.k_ge_three_lower := by
  refine ⟨1 / 24, by norm_num, Filter.frequently_atTop.2 fun N => ?_⟩
  obtain ⟨n, hle, hlt, hprod⟩ := exists_good N
  refine ⟨n, ?_, ?_⟩
  · have := Nat.lt_two_pow_self (n := N)
    have : 2 ^ N ≤ 2 ^ (N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hnpos : (0 : ℝ) < n := by
      have : 0 < n := lt_of_lt_of_le (by positivity) hle
      exact_mod_cast this
    have hlog : Real.log n ≤ 48 * 2 ^ N := by
      have h1 : Real.log n ≤ Real.log ((49 : ℝ) ^ 2 ^ N) :=
        Real.log_le_log hnpos (by exact_mod_cast hlt.le)
      rw [Real.log_pow] at h1
      have h2 : Real.log 49 ≤ 49 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      push_cast at h1
      have : (0 : ℝ) ≤ 2 ^ N := by positivity
      nlinarith
    have hprod' : (2 : ℝ) ^ (N + 1) * (n : ℝ) ^ 2 ≤
        ((∏ m ∈ .Ico n (n + 3), B 2 m : ℕ) : ℝ) := by exact_mod_cast hprod
    calc 1 / 24 * ((n : ℝ) ^ 2 * Real.log n) ≤ 1 / 24 * ((n : ℝ) ^ 2 * (48 * 2 ^ N)) := by
          gcongr
      _ = (2 : ℝ) ^ (N + 1) * (n : ℝ) ^ 2 := by ring
      _ ≤ _ := hprod'

/-- **Erdős #367, `parts.ii`.** `∏_{n ≤ m < n+k} B₂(m) ≪ n²` fails for `k = 3`. -/
theorem parts_ii : type_of% @_root_.Erdos367.erdos_367.parts.ii := by
  intro h
  obtain ⟨C, hC⟩ := (h 3 (by norm_num)).bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n, hle, -, hprod⟩ := exists_good (j + N)
  have hNn : N ≤ n := by
    have := Nat.lt_two_pow_self (n := N)
    have : 2 ^ N ≤ 2 ^ (j + N + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hb := hN n hNn
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hle
    exact_mod_cast this
  rw [Real.norm_natCast, Real.rpow_two, Real.norm_of_nonneg (by positivity)] at hb
  have hprod' : (2 : ℝ) ^ (j + N + 1) * (n : ℝ) ^ 2 ≤
      ((∏ m ∈ .Ico n (n + 3), B 2 m : ℕ) : ℝ) := by exact_mod_cast hprod
  have hj' : C < (2 : ℝ) ^ (j + N + 1) :=
    hj.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  nlinarith

end ErdosSwarm.Erdos367
