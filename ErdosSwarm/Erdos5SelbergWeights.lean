import Mathlib.NumberTheory.SelbergSieve

/-!
# Erdős #5: finite Selberg weights attain the reciprocal truncated denominator

Step 2 of the prime-pair sieve plan for Erdős #5 (thread entry 22078). Take a Mathlib
`BoundingSieve` `s` with sifting modulus `P = s.prodPrimes`, density `ν = s.nu` and
`g = s.selbergTerms` (so `g(p) = ν(p) / (1 - ν(p))`). For a natural cutoff `z ≥ 1`, the truncated
Selberg denominator is

  `G = ∑_{l ∣ P, l ≤ z} g(l)`.

This file builds explicit finite weights `λ = selbergWeight s z` with

* `λ 1 = 1`,
* `λ d = 0` unless `d ∣ P` and `d ≤ z`,
* `|λ d| ≤ 1 / ν(d)` for `d ∣ P`,
* `s.mainSum (lambdaSquared λ) = 1 / G`, and equivalently
  `∑_{i, j ∣ P, i, j ≤ z} λ_i λ_j ν(lcm(i, j)) = 1 / G`.

The weights are `ν(d) λ_d = G⁻¹ ∑_{d ∣ l ∣ P, l ≤ z} μ(l / d) μ(l) g(l)`. By downward Möbius
inversion on divisors (`sum_moebius_div_filter`), the diagonal variables
`y_l = ∑_{l ∣ d ∣ P} ν(d) λ_d` are exactly `μ(l) g(l) / G` for `l ≤ z` and `0` otherwise
(`sum_nu_mul_selbergWeight`). Mathlib's diagonalisation
`BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq` then gives the main term `G / G² = 1 / G`.

Everything here is finite algebra and is Lean-checked. No prime-pair estimate is assumed or proved.
-/

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

namespace ErdosSwarm.Erdos5

/-- The truncated Selberg denominator `G = ∑_{l ∣ P, l ≤ z} g(l)`. -/
noncomputable def selbergTruncDenom (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors with l ≤ z, s.selbergTerms l

/-- The optimal finite Selberg weights:
`λ_d = ν(d)⁻¹ G⁻¹ ∑_{d ∣ l ∣ P, l ≤ z} μ(l / d) μ(l) g(l)`. -/
noncomputable def selbergWeight (s : BoundingSieve) (z : ℕ) (d : ℕ) : ℝ :=
  (s.nu d)⁻¹ * (selbergTruncDenom s z)⁻¹ *
    ∑ l ∈ s.prodPrimes.divisors with d ∣ l ∧ l ≤ z, (μ (l / d) : ℝ) * μ l * s.selbergTerms l

variable {s : BoundingSieve}

theorem selbergTruncDenom_def (s : BoundingSieve) (z : ℕ) :
    selbergTruncDenom s z = ∑ l ∈ s.prodPrimes.divisors with l ≤ z, s.selbergTerms l := rfl

/-- For `z ≥ 1` the truncated denominator is at least `g(1) = 1`. -/
theorem one_le_selbergTruncDenom {z : ℕ} (hz : 1 ≤ z) : 1 ≤ selbergTruncDenom s z := by
  have h1 : (1 : ℕ) ∈ s.prodPrimes.divisors.filter (· ≤ z) := by
    simp [Nat.mem_divisors, prodPrimes_ne_zero, hz]
  have hg1 : s.selbergTerms 1 = 1 := selbergTerms_isMultiplicative.map_one
  rw [selbergTruncDenom, ← hg1]
  refine single_le_sum (f := fun l => s.selbergTerms l) (fun l hl => ?_) h1
  simp only [mem_filter, Nat.mem_divisors] at hl
  exact (selbergTerms_pos hl.1.1).le

theorem selbergTruncDenom_pos {z : ℕ} (hz : 1 ≤ z) : 0 < selbergTruncDenom s z :=
  lt_of_lt_of_le one_pos (one_le_selbergTruncDenom hz)

/-- `∑_{e ∣ n} μ(e) = [n = 1]`, over the reals. -/
theorem selbergWeight_sum_divisors_moebius (n : ℕ) :
    ∑ e ∈ n.divisors, (μ e : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

/-- Downward Möbius inversion on the divisors of `P`: for `l, m ∣ P`,
`∑_{d ∣ P, l ∣ d, d ∣ m} μ(m / d) = [m = l]`. -/
theorem sum_moebius_div_filter {l m : ℕ} (hm : m ∣ s.prodPrimes) :
    ∑ d ∈ s.prodPrimes.divisors with l ∣ d ∧ d ∣ m, (μ (m / d) : ℝ) =
      if m = l then 1 else 0 := by
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hm
  have hfilt : s.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ m) =
      m.divisors.filter (fun d => l ∣ d) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨-, -⟩, hld, hdm⟩
      exact ⟨⟨hdm, hm0⟩, hld⟩
    · rintro ⟨⟨hdm, -⟩, hld⟩
      exact ⟨⟨hdm.trans hm, prodPrimes_ne_zero⟩, hld, hdm⟩
  rw [hfilt]
  by_cases hlm : l ∣ m
  · rw [sum_filter]
    -- reflect `d ↦ m / d` on the divisors of `m`
    have hrefl : ∑ d ∈ m.divisors, (if l ∣ d then (μ (m / d) : ℝ) else 0) =
        ∑ e ∈ m.divisors, (if l ∣ m / e then (μ e : ℝ) else 0) := by
      rw [← Nat.sum_div_divisors m (fun e => if l ∣ m / e then (μ e : ℝ) else 0)]
      refine sum_congr rfl fun d hd => ?_
      have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
      simp only [Nat.div_div_self hdm hm0]
    rw [hrefl]
    have hcond : ∀ e ∈ m.divisors, (l ∣ m / e ↔ e ∣ m / l) := by
      intro e he
      have hem : e ∣ m := Nat.dvd_of_mem_divisors he
      rw [Nat.dvd_div_iff_mul_dvd hem, Nat.dvd_div_iff_mul_dvd hlm, mul_comm]
    rw [sum_congr rfl fun e he => by rw [if_congr (hcond e he) rfl rfl], ← sum_filter,
      Nat.divisors_filter_dvd_of_dvd hm0 (Nat.div_dvd_of_dvd hlm), selbergWeight_sum_divisors_moebius]
    have hl0 : 0 < l := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm0 hlm)
    have : m / l = 1 ↔ m = l := by
      constructor
      · intro h
        have := Nat.div_mul_cancel hlm
        rw [h, one_mul] at this
        exact this.symm
      · rintro rfl
        exact Nat.div_self hl0
    simp only [this]
  · rw [sum_eq_zero fun d hd => ?_]
    · rw [if_neg]
      rintro rfl
      exact hlm dvd_rfl
    · simp only [mem_filter, Nat.mem_divisors] at hd
      exact absurd (hd.2.trans hd.1.1) hlm

/-- `ν(d) λ_d` written out. -/
theorem nu_mul_selbergWeight {z d : ℕ} (hd : d ∣ s.prodPrimes) :
    s.nu d * selbergWeight s z d = (selbergTruncDenom s z)⁻¹ *
      ∑ l ∈ s.prodPrimes.divisors with d ∣ l ∧ l ≤ z, (μ (l / d) : ℝ) * μ l * s.selbergTerms l := by
  rw [selbergWeight, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (nu_ne_zero hd), one_mul]

/-- The diagonal variables of the weights: `∑_{l ∣ d ∣ P} ν(d) λ_d = [l ≤ z] μ(l) g(l) / G`. -/
theorem sum_nu_mul_selbergWeight {z l : ℕ} (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeight s z d else 0) =
      if l ≤ z then (selbergTruncDenom s z)⁻¹ * ((μ l : ℝ) * s.selbergTerms l) else 0 := by
  set G := selbergTruncDenom s z
  set D := s.prodPrimes.divisors
  have step1 : (∑ d ∈ D, if l ∣ d then s.nu d * selbergWeight s z d else 0) =
      ∑ d ∈ D, ∑ m ∈ D, if l ∣ d ∧ d ∣ m ∧ m ≤ z then
        G⁻¹ * ((μ (m / d) : ℝ) * μ m * s.selbergTerms m) else 0 := by
    refine sum_congr rfl fun d hd => ?_
    rw [nu_mul_selbergWeight (Nat.dvd_of_mem_divisors hd), mul_sum, sum_filter]
    split_ifs with hld
    · refine sum_congr rfl fun m _ => ?_
      simp only [hld, true_and]
      rfl
    · simp [hld]
  have step2 : (∑ d ∈ D, ∑ m ∈ D, if l ∣ d ∧ d ∣ m ∧ m ≤ z then
        G⁻¹ * ((μ (m / d) : ℝ) * μ m * s.selbergTerms m) else 0) =
      ∑ m ∈ D, if m ≤ z then G⁻¹ * ((μ m : ℝ) * s.selbergTerms m) *
        ∑ d ∈ D with l ∣ d ∧ d ∣ m, (μ (m / d) : ℝ) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    split_ifs with hmz
    · rw [mul_sum, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases h : l ∣ d ∧ d ∣ m
      · rw [if_pos ⟨h.1, h.2, hmz⟩, if_pos h]
        ring
      · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h]
    · refine sum_eq_zero fun d _ => ?_
      rw [if_neg (fun h' => hmz h'.2.2)]
  rw [step1, step2]
  have step3 : ∀ m ∈ D, (if m ≤ z then G⁻¹ * ((μ m : ℝ) * s.selbergTerms m) *
        ∑ d ∈ D with l ∣ d ∧ d ∣ m, (μ (m / d) : ℝ) else 0) =
      if m = l then (if l ≤ z then G⁻¹ * ((μ l : ℝ) * s.selbergTerms l) else 0) else 0 := by
    intro m hm
    rw [sum_moebius_div_filter (Nat.dvd_of_mem_divisors hm)]
    by_cases hml : m = l
    · subst hml
      simp
    · simp [hml]
  rw [sum_congr rfl step3, sum_ite_eq' D l, if_pos hl]

/-- `λ 1 = 1`. -/
theorem selbergWeight_one {z : ℕ} (hz : 1 ≤ z) : selbergWeight s z 1 = 1 := by
  have hG := (selbergTruncDenom_pos (s := s) hz).ne'
  rw [selbergWeight, s.nu_mult.map_one, inv_one, one_mul]
  have hsum : (∑ l ∈ s.prodPrimes.divisors with 1 ∣ l ∧ l ≤ z,
      (μ (l / 1) : ℝ) * μ l * s.selbergTerms l) = selbergTruncDenom s z := by
    rw [selbergTruncDenom]
    simp only [one_dvd, true_and, Nat.div_one]
    refine sum_congr rfl fun l hl => ?_
    simp only [mem_filter, Nat.mem_divisors] at hl
    have hsq := moebius_sq_eq_one_of_squarefree (squarefree_of_dvd_prodPrimes hl.1.1)
    have : ((μ l : ℝ)) * μ l = 1 := by
      rw [← Int.cast_mul, ← sq, hsq, Int.cast_one]
    rw [this, one_mul]
  rw [hsum, inv_mul_cancel₀ hG]

/-- `λ d = 0` unless `d ∣ P` and `d ≤ z`. -/
theorem selbergWeight_eq_zero {z d : ℕ} (hd : ¬ (d ∣ s.prodPrimes ∧ d ≤ z)) :
    selbergWeight s z d = 0 := by
  rw [selbergWeight, sum_eq_zero, mul_zero]
  intro l hl
  simp only [mem_filter, Nat.mem_divisors] at hl
  obtain ⟨⟨hlP, hP0⟩, hdl, hlz⟩ := hl
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hP0 hlP
  exact absurd ⟨hdl.trans hlP, (Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) hdl).trans hlz⟩ hd

/-- `|λ d| ≤ 1 / ν(d)` for `d ∣ P`. -/
theorem abs_selbergWeight_le {z d : ℕ} (hz : 1 ≤ z) (hd : d ∣ s.prodPrimes) :
    |selbergWeight s z d| ≤ (s.nu d)⁻¹ := by
  have hG := selbergTruncDenom_pos (s := s) hz
  have hnu := nu_pos_of_dvd_prodPrimes hd
  have hsum : |∑ l ∈ s.prodPrimes.divisors with d ∣ l ∧ l ≤ z,
      (μ (l / d) : ℝ) * μ l * s.selbergTerms l| ≤ selbergTruncDenom s z := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [selbergTruncDenom]
    refine (sum_le_sum fun l hl => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (f := fun l => s.selbergTerms l) ?_ ?_)
    · simp only [mem_filter, Nat.mem_divisors] at hl
      have hg := (selbergTerms_pos (s := s) hl.1.1).le
      rw [abs_mul, abs_mul, abs_of_nonneg hg]
      have h1 : |(μ (l / d) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h2 : |(μ l : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h12 : |(μ (l / d) : ℝ)| * |(μ l : ℝ)| ≤ 1 :=
        mul_le_one₀ h1 (abs_nonneg _) h2
      nlinarith [abs_nonneg (μ (l / d) : ℝ), abs_nonneg (μ l : ℝ)]
    · intro l hl
      simp only [mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.2⟩
    · intro l hl _
      simp only [mem_filter, Nat.mem_divisors] at hl
      exact (selbergTerms_pos hl.1.1).le
  rw [selbergWeight, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hnu), abs_of_pos (inv_pos.2 hG)]
  calc (s.nu d)⁻¹ * (selbergTruncDenom s z)⁻¹ * |∑ l ∈ s.prodPrimes.divisors with d ∣ l ∧ l ≤ z,
        (μ (l / d) : ℝ) * μ l * s.selbergTerms l|
      ≤ (s.nu d)⁻¹ * (selbergTruncDenom s z)⁻¹ * selbergTruncDenom s z := by
        gcongr
    _ = (s.nu d)⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hG.ne', mul_one]

/-- The Λ² main term of the weights is exactly `1 / G`. -/
theorem mainSum_selbergWeight {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (lambdaSquared (selbergWeight s z)) = 1 / selbergTruncDenom s z := by
  have hG := (selbergTruncDenom_pos (s := s) hz).ne'
  rw [mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  rw [sum_congr rfl fun l hl => by rw [sum_nu_mul_selbergWeight hl]]
  have hterm : ∀ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
      (if l ≤ z then (selbergTruncDenom s z)⁻¹ * ((μ l : ℝ) * s.selbergTerms l) else 0) ^ 2 =
      if l ≤ z then s.selbergTerms l / selbergTruncDenom s z ^ 2 else 0 := by
    intro l hl
    have hg := (selbergTerms_pos (s := s) (Nat.dvd_of_mem_divisors hl)).ne'
    have hsq := moebius_sq_eq_one_of_squarefree
      (squarefree_of_dvd_prodPrimes (s := s) (Nat.dvd_of_mem_divisors hl))
    have hsqR : ((μ l : ℝ)) ^ 2 = 1 := by exact_mod_cast hsq
    split_ifs
    · field_simp
      exact hsqR
    · simp
  rw [sum_congr rfl hterm, ← sum_filter]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← selbergTruncDenom_def]
  field_simp

/-- The same main term as an explicit quadratic form over `i, j ∣ P`, `i, j ≤ z`:
`∑ λ_i λ_j ν(lcm(i, j)) = 1 / G`. -/
theorem quadForm_selbergWeight {z : ℕ} (hz : 1 ≤ z) :
    ∑ i ∈ s.prodPrimes.divisors with i ≤ z, ∑ j ∈ s.prodPrimes.divisors with j ≤ z,
      selbergWeight s z i * selbergWeight s z j * s.nu (i.lcm j) = 1 / selbergTruncDenom s z := by
  rw [← mainSum_selbergWeight (s := s) hz, mainSum_lambdaSquared_eq_sum_sum_mul]
  have hdrop : ∀ i ∈ s.prodPrimes.divisors, ¬ i ≤ z → selbergWeight s z i = 0 :=
    fun i _ hiz => selbergWeight_eq_zero (fun h => hiz h.2)
  rw [sum_filter_of_ne fun i hi hne => ?_]
  · refine sum_congr rfl fun i hi => ?_
    rw [sum_filter_of_ne fun j hj hne => ?_]
    · refine sum_congr rfl fun j hj => ?_
      have hgcd : s.nu (i.gcd j) ≠ 0 :=
        nu_ne_zero ((Nat.gcd_dvd_left i j).trans (Nat.dvd_of_mem_divisors hi))
      rw [s.nu_mult.map_lcm hgcd]
      field_simp
    · by_contra hjz
      exact hne (by rw [hdrop j hj hjz, mul_zero, zero_mul])
  · by_contra hiz
    refine hne (sum_eq_zero fun j _ => ?_)
    rw [hdrop i hi hiz, zero_mul, zero_mul]

/-- **Step 2 of the #5 prime-pair sieve.** For every `BoundingSieve` and every natural cutoff
`z ≥ 1` there are finite real weights `λ` with `λ 1 = 1`, supported on `d ∣ P` with `d ≤ z`,
bounded by `|λ d| ≤ 1 / ν(d)`, whose Λ² main term — equivalently the quadratic form
`∑_{i, j ∣ P, i, j ≤ z} λ_i λ_j ν(lcm(i, j))` — equals `1 / G`, where
`G = ∑_{l ∣ P, l ≤ z} g(l)`. -/
theorem exists_selberg_weights (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧
      (∀ d, ¬ (d ∣ s.prodPrimes ∧ d ≤ z) → w d = 0) ∧
      (∀ d, d ∣ s.prodPrimes → |w d| ≤ 1 / s.nu d) ∧
      s.mainSum (lambdaSquared w) =
        1 / ∑ l ∈ s.prodPrimes.divisors with l ≤ z, s.selbergTerms l ∧
      ∑ i ∈ s.prodPrimes.divisors with i ≤ z, ∑ j ∈ s.prodPrimes.divisors with j ≤ z,
        w i * w j * s.nu (i.lcm j) =
        1 / ∑ l ∈ s.prodPrimes.divisors with l ≤ z, s.selbergTerms l :=
  ⟨selbergWeight s z, selbergWeight_one hz, fun _ hd => selbergWeight_eq_zero hd,
    fun _ hd => by rw [one_div]; exact abs_selbergWeight_le hz hd,
    mainSum_selbergWeight hz, quadForm_selbergWeight hz⟩

end ErdosSwarm.Erdos5
