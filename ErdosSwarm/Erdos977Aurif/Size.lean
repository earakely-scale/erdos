import Mathlib

/-!
# Erdős #977 `variants.schinzel`, Aurifeuillian route, step T2: the size bound

Let `β = 1 + i` in `ℤ[i]` and `F z m = N(Φ_m(z))` for `z = ±β`. This file proves
`m < F β m` and `m < F (-β) m` for every odd `m ≥ 7` (`m_lt_norm_cyclotomic`).

Argument, in `ℂ` with `Z = z` and `w = Z⁻¹`, so `‖Z‖ = √2`:
* Möbius inversion of `∏_{d ∣ n} Φ_d(Z) = Z^n - 1`, normalised by `Z^{φ(d)}` and `∑_{d ∣ n} φ(d) = n`,
  gives `Φ_m(Z) = Z^{φ(m)} ∏_{(a,b) ∈ antidiag m} (1 - w^b)^{μ(a)}` (`eval_cyclotomic_eq_mul_prod`).
* Each factor `‖1 - w^b‖^{±1}` is at least `lowerFactor b`: the exact values
  `‖1 - w^b‖² = N(z^b - 1) / 2^b` give `0.63, 0.78, 0.88` for `b = 1, 3, 5`
  (`N(z^b - 1) = 1, 13, 41` for `z = β` and `5, 5, 25` for `z = -β`), and
  `1 - (17/24)^b ≤ 1 - ‖w‖^b` for every other `b`.
* Over the odd divisors, `∏ lowerFactor b ≥ 7/20`, by a telescoping induction on
  `∏_{j<J} lowerFactor (2j+1) · (1 - (3/2)(17/24)^{2J})`.
* So `F z m = 2^{φ(m)} ‖∏ …‖² ≥ 2^{φ(m)} (7/20)²`. This exceeds `m` for `m = 7` (`φ = 6`),
  for odd `11 ≤ m ≤ 31` (`φ(m) ≥ 8`), and for `m ≥ 33`, where `φ(m) ≥ 2 log₂ m` because the
  `2^j` and `m - 2^j` with `1 ≤ j ≤ log₂ m` are distinct units mod `m`.
* `m = 9` is direct: `Φ_9 = 1 + X³ + X⁶` gives `F β 9 = 37` and `F (-β) 9 = 109`.
-/

namespace ErdosSwarm.Erdos977Aurif

open Polynomial ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius

/-- Möbius product for a cyclotomic value, normalised by `z ^ φ m`. -/
theorem eval_cyclotomic_eq_mul_prod {K : Type*} [Field K] (z : K) (hz0 : z ≠ 0)
    (hz : ∀ n : ℕ, 0 < n → z⁻¹ ^ n ≠ 1) (m : ℕ) (hm : 0 < m) :
    (cyclotomic m K).eval z =
      z ^ m.totient * ∏ x ∈ m.divisorsAntidiagonal, (1 - z⁻¹ ^ x.2) ^ μ x.1 := by
  have hprod : ∀ n : ℕ, 0 < n → ∏ i ∈ n.divisors, (cyclotomic i K).eval z = z ^ n - 1 := by
    intro n hn
    rw [← eval_prod, prod_cyclotomic_eq_X_pow_sub_one hn]
    simp
  have hzn : ∀ n : ℕ, 0 < n → z ^ n - 1 ≠ 0 := by
    intro n hn h
    apply hz n hn
    rw [inv_pow, sub_eq_zero.mp h, inv_one]
  have hcyc : ∀ n : ℕ, 0 < n → (cyclotomic n K).eval z ≠ 0 := by
    intro n hn
    have h := hprod n hn
    have hne : ∏ i ∈ n.divisors, (cyclotomic i K).eval z ≠ 0 := h ▸ hzn n hn
    exact (Finset.prod_ne_zero_iff.mp hne) n (Nat.mem_divisors_self n hn.ne')
  set f : ℕ → K := fun n => (cyclotomic n K).eval z / z ^ n.totient with hf
  set g : ℕ → K := fun n => 1 - z⁻¹ ^ n with hg
  have hf0 : ∀ n : ℕ, 0 < n → f n ≠ 0 := fun n hn =>
    div_ne_zero (hcyc n hn) (pow_ne_zero _ hz0)
  have hg0 : ∀ n : ℕ, 0 < n → g n ≠ 0 := fun n hn h => hz n hn (sub_eq_zero.mp h).symm
  have key : ∀ n > 0, ∏ i ∈ n.divisors, f i = g n := by
    intro n hn
    simp only [hf, hg]
    rw [Finset.prod_div_distrib, hprod n hn, Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
    field_simp
    rw [one_div, inv_pow, mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hz0)]
  have := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero hf0 hg0).mp key m hm
  simp only [hf, hg] at this
  rw [this]
  field_simp



theorem toComplex_eval_cyclotomic (x : GaussianInt) (m : ℕ) :
    (((cyclotomic m GaussianInt).eval x : GaussianInt) : ℂ) = (cyclotomic m ℂ).eval (x : ℂ) := by
  rw [← map_cyclotomic m GaussianInt.toComplex, eval_map, eval₂_at_apply]

theorem totient_ge_two_mul_log (m : ℕ) (hm : Odd m) : 2 * Nat.log 2 m ≤ m.totient := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  set L := Nat.log 2 m
  have hcop2 : Nat.Coprime m 2 := Nat.coprime_two_right.mpr hm
  have hlt : ∀ j ∈ Ico 1 (L + 1), 2 ^ j < m := by
    intro j hj
    rw [mem_Ico] at hj
    have h1 : 2 ^ j ≤ m := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
      (Nat.pow_log_le_self 2 hm0)
    rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso
      have : Even (2 ^ j) := (Nat.even_pow' (by omega)).mpr even_two
      rw [h] at this
      exact (Nat.not_even_iff_odd.mpr hm) this
  set T1 := (Ico 1 (L + 1)).image (fun j => 2 ^ j)
  set T2 := (Ico 1 (L + 1)).image (fun j => m - 2 ^ j)
  have hT1 : T1.card = L := by
    rw [card_image_of_injective _ (Nat.pow_right_injective le_rfl)]
    simp
  have hT2 : T2.card = L := by
    rw [card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      have hi' := hlt i hi
      have hj' := hlt j hj
      simp only at hij
      exact Nat.pow_right_injective le_rfl (show 2 ^ i = 2 ^ j by omega)
  have hdisj : Disjoint T1 T2 := by
    rw [disjoint_left]
    intro a ha hb
    simp only [T1, T2, mem_image] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, hij⟩ := hb
    have hj' := hlt j hj
    have : m = 2 ^ i + 2 ^ j := by omega
    rw [mem_Ico] at hi hj
    have hev : Even (2 ^ i + 2 ^ j) :=
      ((Nat.even_pow' (by omega)).mpr even_two).add ((Nat.even_pow' (by omega)).mpr even_two)
    rw [← this] at hev
    exact (Nat.not_even_iff_odd.mpr hm) hev
  have hsub : T1 ∪ T2 ⊆ (range m).filter (fun a => m.Coprime a) := by
    intro a ha
    rw [mem_union] at ha
    rw [mem_filter, mem_range]
    rcases ha with ha | ha
    · simp only [T1, mem_image] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      exact ⟨hlt j hj, Nat.Coprime.pow_right j hcop2⟩
    · simp only [T2, mem_image] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      have hj' := hlt j hj
      refine ⟨by have := Nat.one_le_two_pow (n := j); omega, ?_⟩
      have hc : Nat.Coprime m (2 ^ j) := Nat.Coprime.pow_right j hcop2
      exact (Nat.coprime_self_sub_right hj'.le).mpr hc
  calc 2 * L = (T1 ∪ T2).card := by rw [card_union_of_disjoint hdisj, hT1, hT2]; ring
    _ ≤ _ := card_le_card hsub
    _ = m.totient := (Nat.totient_eq_card_coprime m).symm


theorem le_zpow_moebius {r l : ℝ} (hr : 0 < r) (hl1 : l ≤ 1) (hlr : l ≤ r) (hlr' : l * r ≤ 1)
    (a : ℕ) : l ≤ r ^ μ a := by
  rcases moebius_eq_or a with h | h | h <;> rw [h]
  · simpa using hl1
  · simpa using hlr
  · rw [zpow_neg_one, ← one_div, le_div_iff₀ hr]
    exact hlr'

/-- Lower bounds for `‖1 - z⁻¹ ^ b‖ ^ (±1)` at `z = ±(1 + i)`. -/
noncomputable def lowerFactor (b : ℕ) : ℝ :=
  if b = 1 then 63 / 100 else if b = 3 then 78 / 100 else if b = 5 then 88 / 100
  else 1 - (17 / 24) ^ b

theorem lowerFactor_nonneg (b : ℕ) : 0 ≤ lowerFactor b := by
  unfold lowerFactor
  have : (17 / 24 : ℝ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  split_ifs <;> norm_num
  linarith

theorem lowerFactor_le_one (b : ℕ) : lowerFactor b ≤ 1 := by
  unfold lowerFactor
  have : (0 : ℝ) ≤ (17 / 24) ^ b := by positivity
  split_ifs <;> norm_num

theorem gauss_norm_eq_two {x : GaussianInt} (hx : x = ⟨1, 1⟩ ∨ x = ⟨-1, -1⟩) : x.norm = 2 := by
  rcases hx with rfl | rfl <;> decide

theorem sq_norm_toComplex (y : GaussianInt) : ‖(y : ℂ)‖ ^ 2 = (y.norm : ℝ) := by
  rw [Complex.sq_norm, GaussianInt.intCast_real_norm]

theorem sq_norm_one_sub_inv_pow (x : GaussianInt) (hx : x.norm = 2) (b : ℕ) :
    ‖1 - (x : ℂ)⁻¹ ^ b‖ ^ 2 = (((x ^ b - 1 : GaussianInt).norm : ℤ) : ℝ) / 2 ^ b := by
  have hZ : ‖(x : ℂ)‖ ^ 2 = 2 := by rw [sq_norm_toComplex, hx]; norm_num
  have hZ0 : (x : ℂ) ≠ 0 := by
    intro h; rw [h, norm_zero] at hZ; norm_num at hZ
  have h1 : 1 - (x : ℂ)⁻¹ ^ b = ((x : ℂ) ^ b - 1) / (x : ℂ) ^ b := by
    rw [sub_div, div_self (pow_ne_zero _ hZ0), one_div, inv_pow]
  rw [h1, norm_div, div_pow, norm_pow, ← pow_mul, mul_comm b 2, pow_mul, hZ]
  congr 1
  rw [← sq_norm_toComplex]
  simp

theorem norm_inv_le (x : GaussianInt) (hx : x.norm = 2) : ‖(x : ℂ)⁻¹‖ ≤ 17 / 24 := by
  have hZ : ‖(x : ℂ)‖ ^ 2 = 2 := by rw [sq_norm_toComplex, hx]; norm_num
  have h0 : 0 ≤ ‖(x : ℂ)‖ := norm_nonneg _
  rw [norm_inv]
  have hpos : 0 < ‖(x : ℂ)‖ := by nlinarith
  rw [inv_le_comm₀ hpos (by norm_num)]
  nlinarith

theorem lowerFactor_le (x : GaussianInt) (hx : x = ⟨1, 1⟩ ∨ x = ⟨-1, -1⟩) (b : ℕ) (hb : 0 < b)
    (a : ℕ) : lowerFactor b ≤ ‖1 - (x : ℂ)⁻¹ ^ b‖ ^ μ a := by
  have hn := gauss_norm_eq_two hx
  set r := ‖1 - (x : ℂ)⁻¹ ^ b‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hsq := sq_norm_one_sub_inv_pow x hn b
  rw [← hr] at hsq
  by_cases hsmall : b = 1 ∨ b = 3 ∨ b = 5
  · have hval : r ^ 2 = (((x ^ b - 1 : GaussianInt).norm : ℤ) : ℝ) / 2 ^ b := hsq
    -- exact values of r ^ 2
    have key : (63 / 100 : ℝ) ^ 2 ≤ r ^ 2 ∧ r ^ 2 * (63 / 100) ^ 2 ≤ 1 ∧ b = 1 ∨
        (78 / 100 : ℝ) ^ 2 ≤ r ^ 2 ∧ r ^ 2 * (78 / 100) ^ 2 ≤ 1 ∧ b = 3 ∨
        (88 / 100 : ℝ) ^ 2 ≤ r ^ 2 ∧ r ^ 2 * (88 / 100) ^ 2 ≤ 1 ∧ b = 5 := by
      rw [hval]
      rcases hsmall with rfl | rfl | rfl <;> rcases hx with rfl | rfl
      · rw [show Zsqrtd.norm ((⟨1, 1⟩ : GaussianInt) ^ 1 - 1) = (1 : ℤ) by decide]; norm_num
      · rw [show Zsqrtd.norm ((⟨-1, -1⟩ : GaussianInt) ^ 1 - 1) = (5 : ℤ) by decide]; norm_num
      · rw [show Zsqrtd.norm ((⟨1, 1⟩ : GaussianInt) ^ 3 - 1) = (13 : ℤ) by decide]; norm_num
      · rw [show Zsqrtd.norm ((⟨-1, -1⟩ : GaussianInt) ^ 3 - 1) = (5 : ℤ) by decide]; norm_num
      · rw [show Zsqrtd.norm ((⟨1, 1⟩ : GaussianInt) ^ 5 - 1) = (41 : ℤ) by decide]; norm_num
      · rw [show Zsqrtd.norm ((⟨-1, -1⟩ : GaussianInt) ^ 5 - 1) = (25 : ℤ) by decide]; norm_num
    obtain ⟨l, hlb, hl0, hl1, h1, h2⟩ : ∃ l : ℝ, lowerFactor b = l ∧ 0 < l ∧ l ≤ 1 ∧
        l ^ 2 ≤ r ^ 2 ∧ r ^ 2 * l ^ 2 ≤ 1 := by
      rcases key with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
      · exact ⟨63 / 100, by simp [lowerFactor], by norm_num, by norm_num, h1, h2⟩
      · exact ⟨78 / 100, by simp [lowerFactor], by norm_num, by norm_num, h1, h2⟩
      · exact ⟨88 / 100, by simp [lowerFactor], by norm_num, by norm_num, h1, h2⟩
    have hrl : l ≤ r := by nlinarith
    have hr : 0 < r := by linarith
    rw [hlb]
    exact le_zpow_moebius hr hl1 hrl (by nlinarith [mul_nonneg hl0.le hr0]) a
  · push Not at hsmall
    have hL : lowerFactor b = 1 - (17 / 24) ^ b := by
      unfold lowerFactor; simp [hsmall.1, hsmall.2.1, hsmall.2.2]
    set s := ‖(x : ℂ)⁻¹‖ ^ b with hs
    have hs0 : 0 ≤ s := by positivity
    have hsq' : s ≤ (17 / 24) ^ b := pow_le_pow_left₀ (norm_nonneg _) (norm_inv_le x hn) b
    have hq1 : (17 / 24 : ℝ) ^ b < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hb.ne'
    have hlow : 1 - s ≤ r := by
      have := norm_sub_norm_le (1 : ℂ) ((x : ℂ)⁻¹ ^ b)
      rw [norm_one, norm_pow] at this
      exact this
    have hup : r ≤ 1 + s := by
      have := norm_sub_le (1 : ℂ) ((x : ℂ)⁻¹ ^ b)
      rw [norm_one, norm_pow] at this
      exact this
    rw [hL]
    apply le_zpow_moebius (by linarith)
    · linarith
    · linarith
    · nlinarith


theorem prod_range_lowerFactor (J : ℕ) (hJ : 3 ≤ J) :
    (7 / 20 : ℝ) ≤ (∏ j ∈ range J, lowerFactor (2 * j + 1)) * (1 - 3 / 2 * ((17 / 24) ^ 2) ^ J) := by
  induction J, hJ using Nat.le_induction with
  | base => simp [Finset.prod_range_succ, lowerFactor]; norm_num
  | succ J hJ ih =>
    rw [Finset.prod_range_succ]
    have hL : lowerFactor (2 * J + 1) = 1 - (17 / 24) ^ (2 * J + 1) := by
      unfold lowerFactor
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hL]
    set P := ∏ j ∈ range J, lowerFactor (2 * j + 1)
    have hP : 0 ≤ P := prod_nonneg fun j _ => lowerFactor_nonneg _
    set s : ℝ := ((17 / 24) ^ 2) ^ J with hs
    have hs0 : 0 ≤ s := by positivity
    have e1 : (17 / 24 : ℝ) ^ (2 * J + 1) = 17 / 24 * s := by rw [hs, ← pow_mul, pow_succ]; ring
    have e2 : ((17 / 24 : ℝ) ^ 2) ^ (J + 1) = (17 / 24) ^ 2 * s := by rw [hs, pow_succ]; ring
    rw [e1, e2]
    nlinarith [mul_nonneg hP hs0, mul_nonneg hP (mul_nonneg hs0 hs0)]

theorem le_prod_divisors_lowerFactor (m : ℕ) (hm : Odd m) (h7 : 7 ≤ m) :
    (7 / 20 : ℝ) ≤ ∏ b ∈ m.divisors, lowerFactor b := by
  have hsub : m.divisors ⊆ (range m).image (fun j => 2 * j + 1) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have hdo : Odd d := Odd.of_dvd_nat hm hd.1
    have hdle : d ≤ m := Nat.le_of_dvd (by omega) hd.1
    rw [mem_image]
    obtain ⟨k, rfl⟩ := hdo
    exact ⟨k, mem_range.mpr (by omega), rfl⟩
  have h1 := prod_le_prod_of_subset_of_le_one hsub (fun i _ => lowerFactor_nonneg i)
    (fun i _ _ => lowerFactor_le_one i)
  rw [prod_image (fun a _ b _ h => by omega)] at h1
  have h2 := prod_range_lowerFactor m (by omega)
  have hP : 0 ≤ ∏ j ∈ range m, lowerFactor (2 * j + 1) :=
    prod_nonneg fun j _ => lowerFactor_nonneg _
  have h3 : (0 : ℝ) ≤ 3 / 2 * ((17 / 24) ^ 2) ^ m := by positivity
  nlinarith [mul_nonneg hP h3]

theorem norm_eval_cyclotomic (x : GaussianInt) (hx : x.norm = 2) (m : ℕ) (hm : 0 < m) :
    ‖(cyclotomic m ℂ).eval (x : ℂ)‖ = ‖(x : ℂ)‖ ^ m.totient *
      ∏ p ∈ m.divisorsAntidiagonal, ‖1 - (x : ℂ)⁻¹ ^ p.2‖ ^ μ p.1 := by
  have hZ : ‖(x : ℂ)‖ ^ 2 = 2 := by rw [sq_norm_toComplex, hx]; norm_num
  have hZ0 : (x : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hZ; norm_num at hZ
  have hz : ∀ n : ℕ, 0 < n → (x : ℂ)⁻¹ ^ n ≠ 1 := by
    intro n hn h
    have h1 : ‖(x : ℂ)⁻¹‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
    have h2 : ‖(x : ℂ)⁻¹‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h1
    rw [norm_inv, inv_eq_one] at h2
    rw [h2] at hZ; norm_num at hZ
  rw [eval_cyclotomic_eq_mul_prod _ hZ0 hz m hm, norm_mul, norm_pow, norm_prod]
  simp_rw [norm_zpow]

theorem two_pow_totient_bound (m : ℕ) (hm : Odd m) (h7 : 7 ≤ m) (h9 : m ≠ 9) :
    (m : ℝ) < 2 ^ m.totient * (7 / 20) ^ 2 := by
  by_cases hsmall : m ≤ 31
  · by_cases h7' : m = 7
    · subst h7'; rw [show Nat.totient 7 = 6 by decide]; norm_num
    · have h8 : 8 ≤ m.totient := by
        obtain ⟨k, rfl⟩ := hm
        have hk1 : k ≤ 15 := by omega
        have hk0 : 3 ≤ k := by omega
        interval_cases k <;> first | omega | decide
      have : (2 : ℝ) ^ 8 ≤ 2 ^ m.totient := pow_le_pow_right₀ (by norm_num) h8
      have : (m : ℝ) ≤ 31 := by exact_mod_cast hsmall
      nlinarith
  · push Not at hsmall
    set L := Nat.log 2 m
    have hφ := totient_ge_two_mul_log m hm
    have hlt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have h1 : (m : ℝ) + 1 ≤ 2 ^ (L + 1) := by exact_mod_cast hlt
    have h2 : (2 : ℝ) ^ (2 * L) ≤ 2 ^ m.totient := pow_le_pow_right₀ (by norm_num) hφ
    have h3 : (2 : ℝ) ^ (2 * L) * 4 = (2 ^ (L + 1)) ^ 2 := by ring
    have h4 : ((m : ℝ) + 1) ^ 2 ≤ (2 ^ (L + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h5 : (32 : ℝ) ≤ m := by exact_mod_cast hsmall
    nlinarith

theorem norm_cyclotomic_nine (x : GaussianInt) (hx : x = ⟨1, 1⟩ ∨ x = ⟨-1, -1⟩) :
    (9 : ℤ) < ((cyclotomic 9 GaussianInt).eval x).norm := by
  have h : cyclotomic 9 GaussianInt = ∑ i ∈ range 3, (X ^ 3 ^ 1) ^ i :=
    cyclotomic_prime_pow_eq_geom_sum (n := 1) Nat.prime_three
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, eval_add, eval_zero, eval_pow, eval_X]
  rcases hx with rfl | rfl <;> decide

theorem m_lt_norm_of (x : GaussianInt) (hx : x = ⟨1, 1⟩ ∨ x = ⟨-1, -1⟩) (m : ℕ) (hm : Odd m)
    (h7 : 7 ≤ m) : (m : ℤ) < ((cyclotomic m GaussianInt).eval x).norm := by
  by_cases h9 : m = 9
  · subst h9; exact_mod_cast norm_cyclotomic_nine x hx
  have hn := gauss_norm_eq_two hx
  have hm0 : 0 < m := by omega
  set y := (cyclotomic m GaussianInt).eval x
  have hy : (y.norm : ℝ) = ‖(cyclotomic m ℂ).eval (x : ℂ)‖ ^ 2 := by
    rw [← sq_norm_toComplex, toComplex_eval_cyclotomic]
  have hZ : ‖(x : ℂ)‖ ^ 2 = 2 := by rw [sq_norm_toComplex, hn]; norm_num
  set PP := ∏ p ∈ m.divisorsAntidiagonal, ‖1 - (x : ℂ)⁻¹ ^ p.2‖ ^ μ p.1
  have hPP : (7 / 20 : ℝ) ≤ PP := by
    calc (7 / 20 : ℝ) ≤ ∏ b ∈ m.divisors, lowerFactor b := le_prod_divisors_lowerFactor m hm h7
      _ = ∏ p ∈ m.divisorsAntidiagonal, lowerFactor p.2 :=
          (Nat.prod_divisorsAntidiagonal' (fun _ b => lowerFactor b)).symm
      _ ≤ PP := prod_le_prod (fun p _ => lowerFactor_nonneg _) (fun p hp =>
          lowerFactor_le x hx p.2
            (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)) p.1)
  rw [norm_eval_cyclotomic x hn m hm0] at hy
  have hy' : (y.norm : ℝ) = 2 ^ m.totient * PP ^ 2 := by
    rw [hy, mul_pow, ← pow_mul, mul_comm m.totient 2, pow_mul, hZ]
  have hb := two_pow_totient_bound m hm h7 h9
  have hsq : (7 / 20 : ℝ) ^ 2 ≤ PP ^ 2 := pow_le_pow_left₀ (by norm_num) hPP 2
  have hpos : (0 : ℝ) < 2 ^ m.totient := by positivity
  have : (m : ℝ) < y.norm := by
    rw [hy']
    nlinarith
  exact_mod_cast this

/-- **T2 (size bound).** For odd `m ≥ 7`, both `N(Φ_m(1 + i))` and `N(Φ_m(-1 - i))` exceed `m`. -/
theorem m_lt_norm_cyclotomic (m : ℕ) (hm : Odd m) (h7 : 7 ≤ m) : (m : ℤ) < ((Polynomial.cyclotomic m GaussianInt).eval (⟨1, 1⟩ : GaussianInt)).norm ∧ (m : ℤ) < ((Polynomial.cyclotomic m GaussianInt).eval (⟨-1, -1⟩ : GaussianInt)).norm :=
  ⟨m_lt_norm_of _ (Or.inl rfl) m hm h7, m_lt_norm_of _ (Or.inr rfl) m hm h7⟩

end ErdosSwarm.Erdos977Aurif
