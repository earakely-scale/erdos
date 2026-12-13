import ErdosSwarm.Erdos990Extremal

/-!
# Erdős #990: the counterexample variant, and FC's `erdos_990` (the conjecture is false)

For every `n ≥ 1` we build `f = extremal s x` (from `ErdosSwarm.Erdos990Extremal`) with
`n` nonzero coefficients, an `(n - 1)`-fold root at a positive real `x`, and `M f < 3`.

* `s = expSet L (n - 1) = {0} ∪ {L ^ j : j < n - 1}` with `L = 2 ^ (6 + 2 (8 n² + 8))`.
* `x` is chosen so that `x⁻¹ ^ D = 2 D^(n-1) / P0 s` (`D = max s`, `P0 s` the product of the
  nonzero exponents). Then the top coefficient is between 2 and `2 / ε` times the constant one,
  the `X¹` coefficient is about the constant one, and all others are `O(1/L)` of it, so
  `M ≤ (1 + 2/ε + 1.0302/ε) / √2 < 3`, where `1.0302 = 51/50 · 101/100`
  (`M_extremal_lt_three`, `exists_M_lt_three`).
* `erdos_990_counterexample : type_of% Erdos990.erdos_990.variants.counterexample`, and
  `erdos_990 : type_of% Erdos990.erdos_990` through `erdos_990_of_counterexample`.

The construction is the cc-amber-ibis one from the swarm thread (founder's independent check:
`M ≈ 2.84` at `L = 100`); here `L` is much larger, to keep the estimates crude.
-/

namespace ErdosSwarm.Erdos990

open Polynomial Finset

theorem abs_wt (s : Finset ℕ) (i : ℕ) :
    |(wt s i : ℝ)| = (∏ m ∈ s.erase i, |(i : ℝ) - m|)⁻¹ := by
  rw [wt, Lagrange.nodalWeight, abs_prod, ← prod_inv_distrib]
  simp [abs_inv]

theorem dist_bounds {L : ℝ} (hL : 1 ≤ L) {s : Finset ℕ}
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a < b → L * a ≤ b) {i m : ℕ} (hi : i ∈ s) (hm : m ∈ s)
    (hne : m ≠ i) :
    (1 - L⁻¹) * max (i : ℝ) m ≤ |(i : ℝ) - m| ∧ |(i : ℝ) - m| ≤ max (i : ℝ) m := by
  have hL0 : 0 < L := by linarith
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases lt_or_gt_of_ne hne with h | h
  · have hsp := hsep m hm i hi h
    have hmi : (m : ℝ) < i := by exact_mod_cast h
    rw [max_eq_left hmi.le, abs_of_pos (by linarith)]
    refine ⟨?_, by linarith⟩
    have : (m : ℝ) ≤ i / L := by rw [le_div_iff₀ hL0]; linarith
    rw [sub_mul, one_mul, inv_mul_eq_div]
    linarith
  · have hsp := hsep i hi m hm h
    have hmi : (i : ℝ) < m := by exact_mod_cast h
    rw [max_eq_right hmi.le, abs_of_neg (by linarith)]
    refine ⟨?_, by linarith⟩
    have : (i : ℝ) ≤ m / L := by rw [le_div_iff₀ hL0]; linarith
    rw [sub_mul, one_mul, inv_mul_eq_div]
    linarith

theorem prod_dist_bounds {L : ℝ} (hL : 1 ≤ L) {s : Finset ℕ}
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a < b → L * a ≤ b) {i : ℕ} (hi : i ∈ s) :
    (1 - L⁻¹) ^ (#s - 1) * ∏ m ∈ s.erase i, max (i : ℝ) m ≤ ∏ m ∈ s.erase i, |(i : ℝ) - m| ∧
      ∏ m ∈ s.erase i, |(i : ℝ) - m| ≤ ∏ m ∈ s.erase i, max (i : ℝ) m := by
  have hc : #(s.erase i) = #s - 1 := card_erase_of_mem hi
  have hL1 : 0 ≤ 1 - L⁻¹ := by have := inv_le_one_of_one_le₀ hL; linarith
  constructor
  · rw [← hc, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => mul_nonneg hL1 (le_max_of_le_left (Nat.cast_nonneg _)))
      fun m hm => (dist_bounds hL hsep hi (mem_of_mem_erase hm) (ne_of_mem_erase hm)).1
  · exact prod_le_prod (fun _ _ => abs_nonneg _)
      fun m hm => (dist_bounds hL hsep hi (mem_of_mem_erase hm) (ne_of_mem_erase hm)).2

/-- The product of the nonzero exponents. -/
noncomputable def P0 (s : Finset ℕ) : ℝ := ∏ m ∈ s.erase 0, (m : ℝ)

theorem abs_wt_zero (s : Finset ℕ) : |(wt s 0 : ℝ)| = (P0 s)⁻¹ := by
  rw [abs_wt, P0]
  congr 1
  exact prod_congr rfl fun m _ => by simp

theorem P0_pos (s : Finset ℕ) : 0 < P0 s :=
  prod_pos fun _ hm => Nat.cast_pos.2 (Nat.pos_of_ne_zero (ne_of_mem_erase hm))

theorem P0_le_prod_max {s : Finset ℕ} (h0 : 0 ∈ s) {i : ℕ} (hi : i ∈ s) (hi0 : i ≠ 0) :
    P0 s ≤ ∏ m ∈ s.erase i, max (i : ℝ) m := by
  have h0' : 0 ∈ s.erase i := mem_erase.2 ⟨Ne.symm hi0, h0⟩
  have hi' : i ∈ s.erase 0 := mem_erase.2 ⟨hi0, hi⟩
  rw [P0, ← mul_prod_erase _ _ h0', ← mul_prod_erase _ _ hi', erase_right_comm]
  simp only [Nat.cast_zero, max_eq_left (Nat.cast_nonneg i)]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun m _ => Nat.cast_nonneg m) fun m _ => le_max_right _ _) (Nat.cast_nonneg i)

theorem L_mul_P0_le_prod_max {L : ℝ} (hL : 1 ≤ L) {s : Finset ℕ}
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a < b → L * a ≤ b) (h0 : 0 ∈ s) (h1 : 1 ∈ s) {i : ℕ}
    (hi : i ∈ s) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    L * P0 s ≤ ∏ m ∈ s.erase i, max (i : ℝ) m := by
  have h0' : 0 ∈ s.erase i := mem_erase.2 ⟨Ne.symm hi0, h0⟩
  have hi' : i ∈ s.erase 0 := mem_erase.2 ⟨hi0, hi⟩
  have h1' : 1 ∈ (s.erase i).erase 0 := mem_erase.2 ⟨one_ne_zero, mem_erase.2 ⟨Ne.symm hi1, h1⟩⟩
  have hLi : L ≤ i := by
    have := hsep 1 h1 i hi (by omega)
    simpa using this
  rw [P0, ← mul_prod_erase _ _ h0', ← mul_prod_erase _ _ hi', erase_right_comm,
    ← mul_prod_erase _ _ h1', ← mul_prod_erase _ _ h1']
  simp only [Nat.cast_zero, Nat.cast_one, max_eq_left (Nat.cast_nonneg i), one_mul]
  have hrest : ∏ m ∈ ((s.erase i).erase 0).erase 1, (m : ℝ) ≤
      ∏ m ∈ ((s.erase i).erase 0).erase 1, max (i : ℝ) m :=
    prod_le_prod (fun m _ => Nat.cast_nonneg m) fun m _ => le_max_right _ _
  have hmax : L ≤ max (i : ℝ) 1 := le_max_of_le_left hLi
  have hp : 0 ≤ ∏ m ∈ ((s.erase i).erase 0).erase 1, (m : ℝ) :=
    prod_nonneg fun m _ => Nat.cast_nonneg m
  have hi0' : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  calc L * ((i : ℝ) * ∏ m ∈ ((s.erase i).erase 0).erase 1, (m : ℝ))
      = (i : ℝ) * (L * ∏ m ∈ ((s.erase i).erase 0).erase 1, (m : ℝ)) := by ring
    _ ≤ (i : ℝ) * (max (i : ℝ) 1 * ∏ m ∈ ((s.erase i).erase 0).erase 1, max (i : ℝ) m) := by
        apply mul_le_mul_of_nonneg_left _ hi0'
        exact mul_le_mul hmax hrest hp (le_trans (by linarith) hmax)

theorem prod_max_top {s : Finset ℕ} (hs : s.Nonempty) :
    ∏ m ∈ s.erase (s.max' hs), max ((s.max' hs : ℕ) : ℝ) m = ((s.max' hs : ℕ) : ℝ) ^ (#s - 1) := by
  rw [← card_erase_of_mem (s.max'_mem hs), ← prod_const]
  exact prod_congr rfl fun m hm =>
    max_eq_left (by exact_mod_cast s.le_max' m (mem_of_mem_erase hm))

theorem natDegree_extremal {F : Type*} [Field F] [CharZero F] {s : Finset ℕ} (hs : s.Nonempty)
    {t : F} (ht : t ≠ 0) : (extremal s t).natDegree = s.max' hs := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_extremal, if_neg]
    intro hNs
    exact absurd (s.le_max' N hNs) (not_le.2 hN)
  · apply le_natDegree_of_ne_zero
    rw [coeff_extremal, if_pos (s.max'_mem hs)]
    exact mul_ne_zero (wt_ne_zero (s.max'_mem hs)) (pow_ne_zero _ (inv_ne_zero ht))

theorem M_extremal {s : Finset ℕ} (hs : s.Nonempty) (h0 : 0 ∈ s) {x : ℝ} (hx : 0 < x) :
    Erdos990.M (extremal s (x : ℂ)) =
      (∑ i ∈ s, |(wt s i : ℝ)| * x⁻¹ ^ i) /
        Real.sqrt (|(wt s 0 : ℝ)| * (|(wt s (s.max' hs) : ℝ)| * x⁻¹ ^ (s.max' hs))) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hcast : ∀ i, (wt s i : ℂ) = ((wt s i : ℝ) : ℂ) := by
    intro i; simp [wt, Lagrange.nodalWeight]
  have hnorm : ∀ i ∈ s, ‖(extremal s (x : ℂ)).coeff i‖ = |(wt s i : ℝ)| * x⁻¹ ^ i := by
    intro i hi
    rw [coeff_extremal, if_pos hi, hcast, norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx]
  unfold Erdos990.M
  rw [leadingCoeff, natDegree_extremal hs hx0, hnorm 0 h0, hnorm _ (s.max'_mem hs), pow_zero,
    mul_one]
  congr 1
  rw [← sum_subset (s₁ := s) (s₂ := range (s.max' hs + 1)) ?_ ?_]
  · exact sum_congr rfl hnorm
  · intro i hi; exact mem_range.2 (Nat.lt_succ_of_le (s.le_max' i hi))
  · intro i _ hi; rw [coeff_extremal, if_neg hi, norm_zero]

theorem abs_wt_le {L : ℝ} (hL : 1 ≤ L) {s : Finset ℕ}
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a < b → L * a ≤ b) {i : ℕ} (hi : i ∈ s) {Q : ℝ} (hQ : 0 < Q)
    (hQle : Q ≤ ∏ m ∈ s.erase i, max (i : ℝ) m) (hε : 0 < (1 - L⁻¹) ^ (#s - 1)) :
    |(wt s i : ℝ)| ≤ ((1 - L⁻¹) ^ (#s - 1) * Q)⁻¹ := by
  rw [abs_wt]
  apply inv_anti₀ (mul_pos hε hQ)
  exact le_trans (mul_le_mul_of_nonneg_left hQle hε.le) (prod_dist_bounds hL hsep hi).1

theorem M_extremal_lt_three {s : Finset ℕ} (hs : s.Nonempty) (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    {L : ℝ} (hL : 1 ≤ L) (hLs : 100 * (#s : ℝ) ≤ L)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a < b → L * a ≤ b) {x : ℝ} (hx : 0 < x)
    (htop : x⁻¹ ^ (s.max' hs) = 2 * ((s.max' hs : ℕ) : ℝ) ^ (#s - 1) / P0 s)
    (hmid : ∀ i ∈ s, i < s.max' hs → x⁻¹ ^ i ≤ 51 / 50) :
    Erdos990.M (extremal s (x : ℂ)) < 3 := by
  rw [M_extremal hs h0 hx]
  set D := s.max' hs with hD
  set y := x⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 hx
  have hDs : D ∈ s := s.max'_mem hs
  have hD0 : D ≠ 0 := by
    intro h; have := s.le_max' 1 h1; omega
  have hP := P0_pos s
  set p := P0 s with hp
  have hLpos : 0 < L := by linarith
  have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  set ε := (1 - L⁻¹) ^ (#s - 1) with hε
  have hcard1 : 1 ≤ #s := card_pos.2 hs
  have hε99 : 99 / 100 ≤ ε := by
    have hb := one_add_mul_le_pow (a := -L⁻¹) (by linarith) (#s - 1)
    have hk : ((#s - 1 : ℕ) : ℝ) * L⁻¹ ≤ 1 / 100 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hLpos]
      rw [Nat.cast_sub hcard1]; push_cast; linarith
    rw [hε, sub_eq_add_neg]; linarith
  have hεpos : 0 < ε := by linarith
  -- the top weight
  have hDpos : (0 : ℝ) < (D : ℝ) ^ (#s - 1) := by
    have : (0 : ℝ) < D := Nat.cast_pos.2 (Nat.pos_of_ne_zero hD0)
    positivity
  have hwD_lo : ((D : ℝ) ^ (#s - 1))⁻¹ ≤ |(wt s D : ℝ)| := by
    rw [abs_wt]
    apply inv_anti₀ (prod_pos fun m hm => abs_pos.2 (sub_ne_zero.2 fun h =>
      ne_of_mem_erase hm (Nat.cast_injective h).symm))
    rw [← prod_max_top hs]; exact (prod_dist_bounds hL hsep hDs).2
  have hwD_hi : |(wt s D : ℝ)| ≤ (ε * (D : ℝ) ^ (#s - 1))⁻¹ :=
    abs_wt_le hL hsep hDs hDpos (prod_max_top hs).ge hεpos
  set u := p * (|(wt s D : ℝ)| * y ^ D) with hu
  have hu_eq : u = 2 * ((D : ℝ) ^ (#s - 1) * |(wt s D : ℝ)|) := by
    rw [hu, htop]; field_simp
  have hu_lo : 2 ≤ u := by
    rw [hu_eq]
    have := mul_le_mul_of_nonneg_left hwD_lo hDpos.le
    rw [mul_inv_cancel₀ hDpos.ne'] at this
    linarith
  have hu_hi : u ≤ 2 / ε := by
    rw [hu_eq]
    have := mul_le_mul_of_nonneg_left hwD_hi hDpos.le
    rw [mul_inv, ← mul_assoc, mul_comm ((D : ℝ) ^ (#s - 1)) ε⁻¹, mul_assoc,
      mul_inv_cancel₀ hDpos.ne', mul_one] at this
    rw [div_eq_mul_inv]; linarith
  -- the middle terms
  set mid := (s.erase 0).erase D with hmid_def
  have hmid_mem : ∀ i ∈ mid, i ∈ s ∧ i ≠ 0 ∧ i < D := by
    intro i hi
    have h1' := ne_of_mem_erase hi
    have h2 := mem_of_mem_erase hi
    exact ⟨mem_of_mem_erase h2, ne_of_mem_erase h2,
      lt_of_le_of_ne (s.le_max' i (mem_of_mem_erase h2)) h1'⟩
  have hterm : ∀ i ∈ mid, |(wt s i : ℝ)| * y ^ i ≤
      51 / 50 * (ε * L * p)⁻¹ + (if i = 1 then 51 / 50 * (ε * p)⁻¹ else 0) := by
    intro i hi
    obtain ⟨his, hi0, hiD⟩ := hmid_mem i hi
    have hyi : y ^ i ≤ 51 / 50 := hmid i his hiD
    have hyi0 : 0 ≤ y ^ i := by positivity
    by_cases hi1 : i = 1
    · rw [if_pos hi1]
      have hw := abs_wt_le hL hsep his hP (P0_le_prod_max h0 his hi0) hεpos
      have : |(wt s i : ℝ)| * y ^ i ≤ (ε * p)⁻¹ * (51 / 50) :=
        mul_le_mul hw hyi hyi0 (by positivity)
      have : 0 ≤ 51 / 50 * (ε * L * p)⁻¹ := by positivity
      linarith
    · rw [if_neg hi1, add_zero]
      have hw := abs_wt_le hL hsep his (by positivity)
        (L_mul_P0_le_prod_max hL hsep h0 h1 his hi0 hi1) hεpos
      rw [← mul_assoc] at hw
      have : |(wt s i : ℝ)| * y ^ i ≤ (ε * L * p)⁻¹ * (51 / 50) :=
        mul_le_mul hw hyi hyi0 (by positivity)
      linarith
  set B := ∑ i ∈ mid, |(wt s i : ℝ)| * y ^ i with hB
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => by positivity
  have hB_le : B ≤ #s * (51 / 50 * (ε * L * p)⁻¹) + 51 / 50 * (ε * p)⁻¹ := by
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, sum_const, sum_ite_eq', nsmul_eq_mul]
    have hmc : (#mid : ℝ) ≤ #s := by
      exact_mod_cast (card_le_card ((erase_subset _ _).trans (erase_subset _ _)))
    have h3 : 0 ≤ 51 / 50 * (ε * L * p)⁻¹ := by positivity
    have h4 : (if 1 ∈ mid then 51 / 50 * (ε * p)⁻¹ else 0) ≤ 51 / 50 * (ε * p)⁻¹ := by
      split_ifs <;> [exact le_rfl; positivity]
    nlinarith
  set ρ := p * B with hρ
  have hρ_hi : ρ ≤ 51 / 50 * (101 / 100) / ε := by
    have : p * B ≤ p * (#s * (51 / 50 * (ε * L * p)⁻¹) + 51 / 50 * (ε * p)⁻¹) :=
      mul_le_mul_of_nonneg_left hB_le hP.le
    have heq : p * (#s * (51 / 50 * (ε * L * p)⁻¹) + 51 / 50 * (ε * p)⁻¹) =
        51 / 50 / ε * (#s / L + 1) := by
      field_simp
    have hsL : (#s : ℝ) / L ≤ 1 / 100 := by rw [div_le_iff₀ hLpos]; linarith
    rw [hρ]
    calc p * B ≤ 51 / 50 / ε * (#s / L + 1) := this.trans heq.le
      _ ≤ 51 / 50 / ε * (101 / 100) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 51 / 50 * (101 / 100) / ε := by ring
  have hρ0 : 0 ≤ ρ := mul_nonneg hP.le hB0
  -- assemble
  have hsplit : ∑ i ∈ s, |(wt s i : ℝ)| * y ^ i =
      |(wt s 0 : ℝ)| * y ^ 0 + (|(wt s D : ℝ)| * y ^ D + B) := by
    rw [← add_sum_erase s _ h0, ← add_sum_erase (s.erase 0) _ (mem_erase.2 ⟨hD0, hDs⟩)]
  rw [hsplit, abs_wt_zero, pow_zero, mul_one]
  have hbD : |(wt s D : ℝ)| * y ^ D = u / p := by rw [hu]; field_simp
  have hBp : B = ρ / p := by rw [hρ]; field_simp
  rw [hbD, hBp]
  have hupos : 0 < u := by linarith
  have hsq : Real.sqrt (p⁻¹ * (u / p)) = Real.sqrt u / p := by
    rw [show p⁻¹ * (u / p) = u / p ^ 2 by field_simp, Real.sqrt_div hupos.le,
      Real.sqrt_sq hP.le]
  rw [hsq]
  have hsu : 1.4142 ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsu0 : 0 < Real.sqrt u := by linarith
  rw [div_lt_iff₀ (div_pos hsu0 hP)]
  have hnum : p⁻¹ + (u / p + ρ / p) = (1 + u + ρ) / p := by field_simp; ring
  rw [hnum, mul_div_assoc', div_lt_div_iff_of_pos_right hP]
  have hu2 : u ≤ 2 / (99 / 100) := hu_hi.trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) hε99)
  have hρ2 : ρ ≤ 51 / 50 * (101 / 100) / (99 / 100) := hρ_hi.trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hε99)
  norm_num at hu2 hρ2
  nlinarith


theorem one_le_P0 (s : Finset ℕ) : 1 ≤ P0 s := by
  rw [P0, ← Nat.cast_prod]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (prod_ne_zero_iff.2 fun m hm => ne_of_mem_erase hm)

/-- A positive real root `x` with `M (extremal s x) < 3`, for a well-separated exponent set. -/
theorem exists_M_lt_three {s : Finset ℕ} (hs : s.Nonempty) (h0 : 0 ∈ s) (h1 : 1 ∈ s) {L : ℕ}
    (hLs : 100 * #s ≤ L) (hsep : ∀ a ∈ s, ∀ b ∈ s, a < b → L * a ≤ b) {B : ℝ}
    (hB : ∀ i ∈ s, (i : ℝ) ≤ B) (hc : 2 * B ^ (#s - 1) ≤ (51 / 50 : ℝ) ^ L) :
    ∃ x : ℝ, 0 < x ∧ Erdos990.M (extremal s (x : ℂ)) < 3 := by
  set D := s.max' hs with hD
  have hDs : D ∈ s := s.max'_mem hs
  have hD1 : 1 ≤ D := s.le_max' 1 h1
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hcard1 : 1 ≤ #s := card_pos.2 hs
  have hL0 : L ≠ 0 := by omega
  have hP := P0_pos s
  set c : ℝ := 2 * (D : ℝ) ^ (#s - 1) / P0 s with hc_def
  have hc0 : 0 < c := by positivity
  have hcB : c ≤ (51 / 50 : ℝ) ^ L := by
    have h1' : c ≤ 2 * (D : ℝ) ^ (#s - 1) := div_le_self (by positivity) (one_le_P0 s)
    have h2 : (D : ℝ) ^ (#s - 1) ≤ B ^ (#s - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hB D hDs) _
    linarith
  set y : ℝ := c ^ ((D : ℝ)⁻¹) with hy_def
  have hy0 : 0 < y := Real.rpow_pos_of_pos hc0 _
  have hyD : y ^ D = c := by
    rw [hy_def, ← Real.rpow_natCast, ← Real.rpow_mul hc0.le, inv_mul_cancel₀ hDpos.ne',
      Real.rpow_one]
  refine ⟨y⁻¹, inv_pos.2 hy0, ?_⟩
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL0
  refine M_extremal_lt_three hs h0 h1 hLR (by exact_mod_cast hLs)
    (fun a ha b hb hab => by exact_mod_cast hsep a ha b hb hab) (inv_pos.2 hy0) ?_ ?_
  · rw [inv_inv, hyD]
  · intro i hi hiD
    rw [inv_inv]
    rcases le_or_gt y 1 with hy1 | hy1
    · exact (pow_le_one₀ hy0.le hy1).trans (by norm_num)
    · by_contra hcon
      rw [not_le] at hcon
      have hlt : (51 / 50 : ℝ) ^ L < (y ^ i) ^ L := pow_lt_pow_left₀ hcon (by norm_num) hL0
      have hiL : i * L ≤ D := by rw [mul_comm]; exact hsep i hi D hDs hiD
      have hle : (y ^ i) ^ L ≤ y ^ D := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hy1.le hiL
      linarith

/-- The exponent set `{0} ∪ {L ^ j : j < k}`. -/
def expSet (L k : ℕ) : Finset ℕ := insert 0 ((range k).image (L ^ ·))

theorem card_expSet {L : ℕ} (hL : 2 ≤ L) (k : ℕ) : #(expSet L k) = k + 1 := by
  rw [expSet, card_insert_of_notMem, card_image_of_injective _ (Nat.pow_right_injective hL),
    card_range]
  simp only [mem_image, not_exists, not_and]
  intro j _ h
  exact absurd h (pow_ne_zero _ (by omega))

theorem sep_expSet {L : ℕ} (hL : 2 ≤ L) (k : ℕ) :
    ∀ a ∈ expSet L k, ∀ b ∈ expSet L k, a < b → L * a ≤ b := by
  intro a ha b hb hab
  simp only [expSet, mem_insert, mem_image, mem_range] at ha hb
  rcases ha with rfl | ⟨j, _, rfl⟩
  · simp
  rcases hb with rfl | ⟨m, _, rfl⟩
  · omega
  have hjm : j < m := (Nat.pow_lt_pow_iff_right (by omega)).1 hab
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) hjm

theorem le_expSet {L : ℕ} (hL : 1 ≤ L) (k : ℕ) : ∀ i ∈ expSet L k, i ≤ L ^ k := by
  intro i hi
  simp only [expSet, mem_insert, mem_image, mem_range] at hi
  rcases hi with rfl | ⟨j, hj, rfl⟩
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right hL hj.le

/-- `b ^ 2 < 4 ^ b`. -/
theorem sq_lt_four_pow (b : ℕ) : b ^ 2 < 4 ^ b := by
  have h := Nat.lt_two_pow_self (n := b)
  calc b ^ 2 < (2 ^ b) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
    _ = 4 ^ b := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- `(51/50)^(64 m) ≥ 2^m`. -/
theorem two_pow_le (m : ℕ) : (2 : ℝ) ^ m ≤ (51 / 50 : ℝ) ^ (64 * m) := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (by norm_num)
  have := one_add_mul_le_pow (a := (1 / 50 : ℝ)) (by norm_num) 64
  norm_num at this ⊢

/-- The separation `L = 2 ^ (6 + 2b)` with `b = 8 n² + 8` works for `n` exponents. -/
theorem bound_expSet (n : ℕ) :
    2 * ((2 ^ (6 + 2 * (8 * n ^ 2 + 8)) : ℕ) : ℝ) ^ n ^ 2 ≤
      (51 / 50 : ℝ) ^ (2 ^ (6 + 2 * (8 * n ^ 2 + 8))) := by
  set b := 8 * n ^ 2 + 8 with hb
  have hexp : 1 + (6 + 2 * b) * n ^ 2 ≤ 4 ^ b := by
    have h := sq_lt_four_pow b
    have : 1 + (6 + 2 * b) * n ^ 2 ≤ b ^ 2 := by rw [hb]; nlinarith
    omega
  have hL : (2 : ℕ) ^ (6 + 2 * b) = 64 * 4 ^ b := by
    rw [pow_add, pow_mul]; norm_num
  have h2 : (2 : ℝ) * ((2 ^ (6 + 2 * b) : ℕ) : ℝ) ^ n ^ 2 = 2 ^ (1 + (6 + 2 * b) * n ^ 2) := by
    push_cast; rw [← pow_mul, pow_add, pow_one]
  rw [h2]
  calc (2 : ℝ) ^ (1 + (6 + 2 * b) * n ^ 2) ≤ 2 ^ (4 ^ b) :=
        pow_le_pow_right₀ (by norm_num) hexp
    _ ≤ (51 / 50 : ℝ) ^ (64 * 4 ^ b) := two_pow_le _
    _ = (51 / 50 : ℝ) ^ (2 ^ (6 + 2 * b)) := by rw [hL]

/-- **Erdős #990, the counterexample variant.** For every `n ≥ 1` there is a polynomial with
`n` nonzero coefficients, nonzero constant term and `M f < 3`, with an `(n - 1)`-fold
positive real root. -/
theorem erdos_990_counterexample : type_of% @_root_.Erdos990.erdos_990.variants.counterexample := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    refine ⟨1, by simp, by rw [← C_1, support_C one_ne_zero, card_singleton], ?_, 1, one_pos,
      by simp⟩
    simp [Erdos990.M]
  set L : ℕ := 2 ^ (6 + 2 * (8 * n ^ 2 + 8)) with hL_def
  have hL2 : 2 ≤ L := by
    rw [hL_def]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  set s := expSet L (n - 1) with hs_def
  have hcard : #s = n := by rw [hs_def, card_expSet hL2]; omega
  have hs : s.Nonempty := card_pos.1 (by omega)
  have h0 : 0 ∈ s := mem_insert_self _ _
  have h1 : 1 ∈ s := mem_insert_of_mem (mem_image.2 ⟨0, mem_range.2 (by omega), pow_zero _⟩)
  have hLs : 100 * #s ≤ L := by
    rw [hcard, hL_def, pow_add, pow_mul]
    have := sq_lt_four_pow (8 * n ^ 2 + 8)
    norm_num
    nlinarith
  have hB : ∀ i ∈ s, (i : ℝ) ≤ (L : ℝ) ^ (n - 1) := fun i hi => by
    exact_mod_cast le_expSet (by omega) (n - 1) i hi
  have hc : 2 * ((L : ℝ) ^ (n - 1)) ^ (#s - 1) ≤ (51 / 50 : ℝ) ^ L := by
    refine le_trans ?_ (bound_expSet n)
    rw [hcard, ← pow_mul]
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    gcongr
    calc (n - 1) * (n - 1) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
        _ = n ^ 2 := (sq n).symm
  obtain ⟨x, hx, hM⟩ := exists_M_lt_three hs h0 h1 hLs (sep_expSet hL2 _) hB hc
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine ⟨extremal s (x : ℂ), ?_, ?_, hM, x, hx, ?_⟩
  · rw [coeff_extremal, if_pos h0, pow_zero, mul_one]
    exact wt_ne_zero h0
  · rw [support_extremal s hx0, hcard]
  · rw [rootMultiplicity_extremal hs hx0, hcard]

/-- **Erdős #990**: FC's `erdos_990` (no constant `C` works), so the conjecture is false. -/
theorem erdos_990 : type_of% @_root_.Erdos990.erdos_990 :=
  erdos_990_of_counterexample erdos_990_counterexample

end ErdosSwarm.Erdos990
