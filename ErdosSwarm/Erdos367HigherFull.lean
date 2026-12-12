import FormalConjectures.ErdosProblems.«367»

/-!
# Erdős Problem 367: `r`-full parts of `k` consecutive integers beat `n^(1+1/(2r))`

FC's `Erdos367.B r n` is the `r`-full part of `n`. This file proves the `research solved`
statement `erdos_367.variants.higher_full_parts`: for `r ≥ 3` and `k ≥ 2` the ratio
`∏_{n ≤ m < n+k} B_r(m) / n^(1+ε)` has `limsup = ⊤` for `ε = 1/(2r)`.

Construction (the one in the FC docstring). For `j ≥ r` put `x = 2^j + 1` and `n = x^r − 1`.

* `B_r(n+1) = B_r(x^r) ≥ x^r`, because every prime of `x^r` occurs at least `r` times;
* `2^j = x − 1 ∣ x^r − 1 = n` and `j ≥ r`, so `B_r(n) ≥ 2^j`;
* every `B_r(m) ≥ 1`, so the product over `[n, n+k)` is at least `2^j · x^r`;
* `n^(1+1/(2r)) ≤ (x^r)^(1+1/(2r)) = x^r · x^(1/2)`, so the ratio is at least `2^j / x^(1/2)`,
  which exceeds any `y` once `2^j ≥ 2y²` (since `x ≤ 2 · 2^j`).
-/

namespace ErdosSwarm.Erdos367

open _root_.Erdos367 Filter

/-- Every `r`-full part is positive. -/
theorem B_pos' (r m : ℕ) : 0 < B r m := by
  unfold B
  refine Finset.prod_pos fun p hp => ?_
  simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hp
  have hpp : p.Prime := by
    by_contra hnp
    exact hp.1 (Nat.factorization_eq_zero_of_not_prime m hnp)
  exact pow_pos hpp.pos _

/-- An `r`-full divisor `d` of `m ≠ 0` (every prime of `d` divides it at least `r` times) is at
most the `r`-full part `B r m`. -/
theorem le_Br_of_dvd {r d m : ℕ} (hm : m ≠ 0) (hdm : d ∣ m)
    (hd : ∀ p ∈ d.primeFactors, r ≤ d.factorization p) : d ≤ B r m := by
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
    _ ≤ B r m := by
        unfold B
        refine Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => ?_) (fun p hp _ => ?_)
        · have h1 := hd p hp
          have h2 := hle p
          have h3 : 0 < d.factorization p :=
            (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hd0
              (Nat.dvd_of_mem_primeFactors hp)
          simp only [Finset.mem_filter, Finsupp.mem_support_iff]
          constructor <;> omega
        · simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hp
          have hpp : p.Prime := by
            by_contra hnp
            exact hp.1 (Nat.factorization_eq_zero_of_not_prime m hnp)
          exact Nat.one_le_pow _ _ hpp.pos

/-- `x^r` is `r`-full for `x ≠ 0`. -/
theorem pow_full {r x : ℕ} (hx : x ≠ 0) :
    ∀ p ∈ (x ^ r).primeFactors, r ≤ (x ^ r).factorization p := by
  intro p hp
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hp
  rw [Nat.primeFactors_pow _ hr] at hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have : 1 ≤ x.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hx
      (Nat.dvd_of_mem_primeFactors hp)
  nlinarith

/-- `2^j` is `r`-full for `r ≤ j`. -/
theorem two_pow_full {r j : ℕ} (hrj : r ≤ j) :
    ∀ p ∈ (2 ^ j).primeFactors, r ≤ (2 ^ j).factorization p := by
  intro p hp
  have hj : j ≠ 0 := by
    rintro rfl
    simp at hp
  rw [Nat.primeFactors_prime_pow hj Nat.prime_two, Finset.mem_singleton] at hp
  subst hp
  rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  exact hrj

/-- **The witness.** For `1 ≤ r ≤ j` and `k ≥ 2`, with `x = 2^j + 1` and `n = x^r − 1`, the
product `∏_{n ≤ m < n+k} B_r(m)` is at least `2^j · x^r`. -/
theorem witness_prod {r j k : ℕ} (hr : 1 ≤ r) (hrj : r ≤ j) (hk : 2 ≤ k) :
    2 ^ j * (2 ^ j + 1) ^ r ≤
      ∏ m ∈ Finset.Ico ((2 ^ j + 1) ^ r - 1) ((2 ^ j + 1) ^ r - 1 + k), B r m := by
  set x := 2 ^ j + 1 with hx
  set n := x ^ r - 1 with hn
  have hx2 : 2 ≤ x := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  have hxr : 2 ≤ x ^ r := le_trans hx2 (Nat.le_self_pow (by omega) x)
  have hn1 : n + 1 = x ^ r := by omega
  have hn0 : n ≠ 0 := by omega
  -- `B_r(n) ≥ 2^j`
  have hdvd : 2 ^ j ∣ n := by
    have h := Nat.sub_dvd_pow_sub_pow x 1 r
    rw [one_pow, show x - 1 = 2 ^ j by omega] at h
    exact h
  have hBn : 2 ^ j ≤ B r n := le_Br_of_dvd hn0 hdvd (two_pow_full hrj)
  -- `B_r(n+1) ≥ x^r`
  have hBn1 : x ^ r ≤ B r (n + 1) := by
    rw [hn1]
    exact le_Br_of_dvd (by positivity) dvd_rfl (pow_full (by omega))
  -- the product contains the two factors `m = n, n + 1`
  have hsub : Finset.Ico n (n + 2) ⊆ Finset.Ico n (n + k) :=
    Finset.Ico_subset_Ico le_rfl (by omega)
  have htwo : ∏ m ∈ Finset.Ico n (n + 2), B r m = B r n * B r (n + 1) := by
    rw [Finset.prod_Ico_eq_prod_range, show n + 2 - n = 2 by omega]
    simp [Finset.prod_range_succ]
  calc 2 ^ j * x ^ r ≤ B r n * B r (n + 1) := Nat.mul_le_mul hBn hBn1
    _ = ∏ m ∈ Finset.Ico n (n + 2), B r m := htwo.symm
    _ ≤ ∏ m ∈ Finset.Ico n (n + k), B r m :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub fun m _ _ => B_pos' r m

/-- **The real estimate.** With `x = 2^j + 1`, `n = x^r − 1` and `ε = 1/(2r)`, every `y` with
`2y² ≤ 2^j` satisfies `y ≤ ∏_{n ≤ m < n+k} B_r(m) / n^(1+ε)`. -/
theorem witness_ratio {r j k : ℕ} (hr : 1 ≤ r) (hrj : r ≤ j) (hk : 2 ≤ k) {y : ℝ}
    (hy : 2 * y ^ 2 ≤ 2 ^ j) :
    y ≤ ((∏ m ∈ Finset.Ico ((2 ^ j + 1) ^ r - 1) ((2 ^ j + 1) ^ r - 1 + k), B r m : ℕ) : ℝ) /
      (((2 ^ j + 1) ^ r - 1 : ℕ) : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) := by
  set x := 2 ^ j + 1 with hx
  set n := x ^ r - 1 with hn
  have hx2 : 2 ≤ x := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  have hxr : 2 ≤ x ^ r := le_trans hx2 (Nat.le_self_pow (by omega) x)
  have hprod := witness_prod (k := k) hr hrj hk
  set P := ∏ m ∈ Finset.Ico n (n + k), B r m with hP
  have hP' : (2 : ℝ) ^ j * (x : ℝ) ^ r ≤ (P : ℝ) := by exact_mod_cast hprod
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hX : (0 : ℝ) < x := by positivity
  have hnX : (n : ℝ) ≤ (x : ℝ) ^ r := by
    have : n ≤ x ^ r := by omega
    exact_mod_cast this
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  -- `n^(1+ε) ≤ x^r · x^(1/2)`
  have hpow : (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) ≤ (x : ℝ) ^ r * (x : ℝ) ^ (1 / 2 : ℝ) := by
    calc (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) ≤ ((x : ℝ) ^ r) ^ (1 + 1 / (2 * (r : ℝ))) :=
          Real.rpow_le_rpow hnpos.le hnX (by positivity)
      _ = (x : ℝ) ^ ((r : ℝ) * (1 + 1 / (2 * (r : ℝ)))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]
      _ = (x : ℝ) ^ ((r : ℝ) + 1 / 2) := by
          congr 1
          field_simp
      _ = (x : ℝ) ^ r * (x : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_add hX, Real.rpow_natCast]
  -- `y · x^(1/2) ≤ 2^j`
  set s := (x : ℝ) ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hss : s * s = x := by
    rw [hs, ← Real.rpow_add hX]
    norm_num
  have hxle : (x : ℝ) ≤ 2 * 2 ^ j := by
    have : x ≤ 2 * 2 ^ j := by
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    exact_mod_cast this
  have hJ : (0 : ℝ) < 2 ^ j := by positivity
  have hys : y * s ≤ 2 ^ j := by
    rcases le_or_gt y 0 with hy0 | hy0
    · nlinarith
    · by_contra hcon
      push Not at hcon
      have h1 : (2 : ℝ) ^ j * 2 ^ j < (y * s) * (y * s) := by nlinarith
      have h2 : (y * s) * (y * s) = y ^ 2 * x := by rw [← hss]; ring
      nlinarith
  have hden : 0 < (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) := Real.rpow_pos_of_pos hnpos _
  rw [le_div_iff₀ hden]
  have hxr0 : (0 : ℝ) < (x : ℝ) ^ r := by positivity
  rcases le_or_gt y 0 with hy0 | hy0
  · have : 0 ≤ (P : ℝ) := by positivity
    nlinarith
  · calc y * (n : ℝ) ^ (1 + 1 / (2 * (r : ℝ))) ≤ y * ((x : ℝ) ^ r * s) := by gcongr
      _ = (y * s) * (x : ℝ) ^ r := by ring
      _ ≤ 2 ^ j * (x : ℝ) ^ r := by gcongr
      _ ≤ P := hP'

/-- **Erdős #367, `variants.higher_full_parts`.** For `r ≥ 3` and `k ≥ 2`, `ε = 1/(2r)` gives
`limsup ∏_{n ≤ m < n+k} B_r(m) / n^(1+ε) = ⊤`. -/
theorem higher_full_parts :
    type_of% @_root_.Erdos367.erdos_367.variants.higher_full_parts := by
  intro r k hr hk
  refine ⟨1 / (2 * (r : ℝ)), by positivity, ?_⟩
  refine (EReal.eq_top_iff_forall_lt _).2 fun y => ?_
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (lt_add_one y)) ?_
  refine le_limsup_of_frequently_le' (Filter.frequently_atTop.2 fun N => ?_)
  obtain ⟨j₀, hj₀⟩ := pow_unbounded_of_one_lt (2 * (y + 1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  set j := j₀ + r + N with hj
  refine ⟨(2 ^ j + 1) ^ r - 1, ?_, ?_⟩
  · have h1 : N < 2 ^ j := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : 2 ^ j + 1 ≤ (2 ^ j + 1) ^ r := Nat.le_self_pow (by omega) _
    omega
  · have hy : 2 * (y + 1) ^ 2 ≤ 2 ^ j :=
      hj₀.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    exact EReal.coe_le_coe_iff.2 (witness_ratio (by omega) (by omega) hk hy)

end ErdosSwarm.Erdos367
