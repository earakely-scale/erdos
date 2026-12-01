import ErdosSwarm.Erdos69SurvivingTail
import ErdosSwarm.Erdos69Reduction
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Affine form of the surviving tail

After the first directions cancel, all arguments are fixed nonnegative shifts
of the same progression. The tail after an arbitrary cutoff has a geometric
error bound.
-/

namespace ErdosSwarm.Erdos69

open Finset
open scoped ArithmeticFunction.omega

/-- The translation in one surviving term. -/
def patternShift (m P : ℕ) (i : PatternLabel m) (k : ℕ) : ℕ :=
  patternDilation m P i * k - patternResidue m P i

theorem patternResidue_le_dilation_mul {m P k : ℕ} (hk : 6 * m ≤ k) (i : PatternLabel m) :
    patternResidue m P i ≤ patternDilation m P i * k := by
  have h0 := (labelOffset_bounds m i).2
  have h1 : (labelOffset m i).toNat ≤ k * (labelDigit m i).toNat := by
    have hv : (labelOffset m i : ℤ) ≤ (k : ℤ) * labelDigit m i :=
      h0.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (labelDigit_bounds m i).1)
    exact_mod_cast (show ((labelOffset m i).toNat : ℤ) ≤ (k : ℤ) * (labelDigit m i).toNat by
      simpa only [Int.toNat_of_nonneg (labelOffset_bounds m i).1,
        Int.toNat_of_nonneg (labelDigit_bounds m i).1] using hv)
  unfold patternDilation patternResidue dilation
  calc
    _ ≤ primorial P * (k * (labelDigit m i).toNat) := Nat.mul_le_mul_left _ h1
    _ ≤ _ := by nlinarith

theorem patternShift_zeroLabel (m P k : ℕ) :
    patternShift m P (zeroPatternLabel m) k = (1 + primorial P) * k := by
  simp [patternShift, patternDilation, patternResidue, dilation]

theorem patternShift_min {m P j k : ℕ} (hj : 6 * m < j) (hjk : j ≤ k) (i : PatternLabel m)
    (hne : i ≠ zeroPatternLabel m ∨ j < k) :
    patternShift m P (zeroPatternLabel m) j < patternShift m P i k := by
  rw [patternShift_zeroLabel, patternShift]
  have hk : 6 * m < (k : ℤ) := by exact_mod_cast hj.trans_le hjk
  have hproj : 0 ≤ (k : ℤ) * labelDigit m i - labelOffset m i := by
    have hkn : (6 * m : ℤ) ≤ (k : ℤ) := by omega
    linarith [mul_le_mul_of_nonneg_right hkn (labelDigit_bounds m i).1, (labelOffset_bounds m i).2]
  have hprim : 0 < (primorial P : ℤ) := by exact_mod_cast primorial_pos P
  have hcast : ((patternDilation m P i * k - patternResidue m P i : ℕ) : ℤ) =
      (1 + primorial P : ℤ) * k + primorial P * ((k : ℤ) * labelDigit m i - labelOffset m i) := by
    rw [Nat.cast_sub (patternResidue_le_dilation_mul (hj.trans_le hjk).le i)]
    simp only [patternDilation, patternResidue, dilation, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Int.toNat_of_nonneg (labelDigit_bounds m i).1, Int.toNat_of_nonneg (labelOffset_bounds m i).1]
    ring
  zify
  rw [hcast]
  rcases hne with hi | hjk'
  · have hp := mul_pos hprim (labelProjection_pos_of_ne_zero m (k : ℤ) hk i hi)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show (j : ℤ) ≤ (k : ℤ) by exact_mod_cast hjk) (by positivity)) (by omega)
  · have hp := mul_nonneg hprim.le hproj
    exact (mul_lt_mul_of_pos_left (show (j : ℤ) < (k : ℤ) by exact_mod_cast hjk') (by positivity : (0 : ℤ) < 1 + primorial P)).trans_le
      (by omega)

private theorem patternArgument_affine {m P y k : ℕ} (hk : 6 * m ≤ k) (i : PatternLabel m)
    (hy : patternResidue m P i ≤ y) (hd : patternDilation m P i ∣ y - patternResidue m P i) :
    patternDilation m P i * (k + (y - patternResidue m P i) / patternDilation m P i) =
      y + patternShift m P i k := by
  rw [Nat.mul_add, Nat.mul_div_cancel' hd, patternShift]
  have h := patternResidue_le_dilation_mul (P := P) hk i
  omega

/-- Finite list of label-and-direction pairs retained by the cutoff. -/
def patternTerms (m H : ℕ) : Finset (PatternLabel m × ℕ) :=
  univ ×ˢ Ico (6 * m + 1) H

/-- The signed weight of a term in the phase. -/
noncomputable def patternWeight (m q : ℕ) (i : PatternLabel m × ℕ) : ℝ :=
  (q : ℝ) * labelSign m i.1 / 2 ^ i.2

theorem sum_abs_patternWeight_le (m H q : ℕ) :
    (∑ i ∈ patternTerms m H, |patternWeight m q i|) ≤
      (q : ℝ) * (9 / 16 : ℝ) ^ m := by
  classical
  have hpos (i : PatternLabel m) (k : ℕ) : |patternWeight m q (i, k)| = (q : ℝ) / 2 ^ k := by
    have hs : |(labelSign m i : ℝ)| = 1 := by exact_mod_cast abs_labelSign m i
    simp [patternWeight, abs_div, abs_mul, hs, abs_of_nonneg (show (0 : ℝ) ≤ q by positivity)]
  unfold patternTerms
  rw [sum_product]
  simp_rw [hpos]
  have hsum : (∑ k ∈ Ico (6 * m + 1) H, (q : ℝ) / 2 ^ k) ≤
      (q : ℝ) / (2 : ℝ) ^ (6 * m) := by
    rw [sum_Ico_eq_sum_range]
    have hterm (k : ℕ) : (q : ℝ) / 2 ^ (6 * m + 1 + k) =
        ((q : ℝ) / 2 ^ (6 * m + 1)) / 2 ^ k := by rw [pow_add, div_div]
    simp_rw [hterm]
    refine ((summable_div_two_pow _).sum_le_tsum _ (fun k _ ↦ by positivity)).trans ?_
    rw [tsum_div_two_pow, pow_succ]
    field_simp
    rfl
  calc
    _ = (36 : ℝ) ^ m * ∑ k ∈ Ico (6 * m + 1) H, (q : ℝ) / 2 ^ k := by
      simp [card_patternLabel, nsmul_eq_mul]
    _ ≤ (36 : ℝ) ^ m * ((q : ℝ) / 2 ^ (6 * m)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [pow_mul, show (2 : ℝ) ^ 6 = 64 by norm_num, show (9 / 16 : ℝ) = 36 / 64 by norm_num, div_pow]
      ring

private theorem omega_le_argument (n : ℕ) : ω n ≤ n := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]
  have h : n.primeFactors ⊆ Icc 1 n := fun p hp ↦
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.le_of_mem_primeFactors hp⟩
  exact (card_le_card h).trans (by simp)

private theorem hasSum_linear_div_two_pow (H : ℕ) :
    HasSum (fun k : ℕ ↦ ((H : ℝ) + k + 1) / 2 ^ (H + k))
      (2 * (H + 2) / (2 : ℝ) ^ H) := by
  have hg : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
    convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have ht : HasSum (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  have h := ((hg.mul_left ((H : ℝ) + 1)).add ht).div_const ((2 : ℝ) ^ H)
  have he (k : ℕ) : ((H : ℝ) + k + 1) / 2 ^ (H + k) =
      (((H : ℝ) + 1) * (1 / 2 : ℝ) ^ k + k * (1 / 2 : ℝ) ^ k) / 2 ^ H := by
    rw [pow_add]
    simp only [div_pow, one_pow]
    ring
  simp_rw [he]
  rw [show 2 * ((H : ℝ) + 2) / 2 ^ H = (((H : ℝ) + 1) * 2 + 2) / 2 ^ H by ring]
  exact h

set_option maxHeartbeats 600000 in
/-- Truncating the surviving directions costs a uniform geometric error. -/
theorem norm_patternPhase_sub_truncation_le {m P y q H B : ℕ}
    (hy : ∀ i, patternResidue m P i < y)
    (hdiv : ∀ i, patternDilation m P i ∣ y - patternResidue m P i)
    (hH : 6 * m + 1 ≤ H) (hB : ∀ i k, y + patternShift m P i k ≤ B * (k + 1)) :
    ‖binaryPhase ((q : ℝ) * signedDilatedTail (labelSign m) (patternDilation m P)
        (fun i ↦ (y - patternResidue m P i) / patternDilation m P i)) -
      binaryPhase (∑ i ∈ patternTerms m H, patternWeight m q i * (ω (y + patternShift m P i.1 i.2) : ℝ))‖ ≤
      2 * Real.pi * q * 36 ^ m * (B : ℝ) * (2 * (H + 2) / 2 ^ H) := by
  classical
  rw [binaryPhase_signedDilatedTail_eq_surviving hy hdiv]
  apply (norm_binaryPhase_sub_le _ _).trans
  let a := patternDilation m P
  let n (i : PatternLabel m) := (y - patternResidue m P i) / a i
  let f (k : ℕ) : ℝ := (signedOmegaCoefficient m P y k : ℝ) / 2 ^ k
  have hn (i : PatternLabel m) : 0 < n i :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt (hy i)) (hdiv i)) (patternDilation_pos m P i)
  have hf_eq (k : ℕ) : f k = ∑ i : PatternLabel m,
      (labelSign m i : ℝ) * ((ω (a i * (k + n i)) : ℝ) / 2 ^ k) := by
    simp only [f, signedOmegaCoefficient, Int.cast_sum, Int.cast_mul, Int.cast_natCast, a, n, sum_div,
      mul_div_assoc]
  have hf : Summable f := by
    change Summable (fun k ↦ f k)
    simp_rw [hf_eq]
    exact summable_sum fun i (_ : i ∈ (univ : Finset (PatternLabel m))) ↦
      (summable_weighted_omega_dilation (patternDilation_pos m P i).ne' (hn i).ne').mul_left _
  let J := 6 * m + 1
  have hfshift : Summable (fun k ↦ f (k + J)) := (summable_nat_add_iff J).mpr hf
  have hsplit := hfshift.sum_add_tsum_nat_add (H - J)
  have hsum : H - J + J = H := Nat.sub_add_cancel hH
  simp only [Nat.add_assoc, hsum] at hsplit
  have hfin : (q : ℝ) * (∑ k ∈ range (H - J), f (k + J)) =
      ∑ i ∈ patternTerms m H, patternWeight m q i * (ω (y + patternShift m P i.1 i.2) : ℝ) := by
    rw [patternTerms, sum_product, sum_comm]
    simp_rw [sum_Ico_eq_sum_range, mul_sum, hf_eq]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have hk : 6 * m ≤ k + J := by dsimp [J]; omega
    have he := patternArgument_affine hk i (hy i).le (hdiv i)
    change (q : ℝ) * ((labelSign m i : ℝ) * ((ω (a i * (k + J + n i)) : ℝ) / 2 ^ (k + J))) = _
    rw [show a i * (k + J + n i) = y + patternShift m P i (k + J) from he]
    rw [Nat.add_comm k J]
    dsimp [patternWeight, J]
    ring
  change 2 * Real.pi * |(q : ℝ) * (∑' k, f (k + J)) -
    (∑ i ∈ patternTerms m H, patternWeight m q i * (ω (y + patternShift m P i.1 i.2) : ℝ))| ≤ _
  rw [← hsplit, mul_add, hfin, add_sub_cancel_left, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ q by positivity)]
  have hfabs (k : ℕ) : |f (k + H)| ≤ (36 : ℝ) ^ m * B * (((H : ℝ) + k + 1) / 2 ^ (H + k)) := by
    rw [hf_eq]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i : PatternLabel m, (B : ℝ) * (((H : ℝ) + k + 1) / 2 ^ (H + k)) := by
        apply sum_le_sum
        intro i _
        have he := patternArgument_affine (m := m) (P := P) (k := k + H)
          (by omega) i (hy i).le (hdiv i)
        have hs : |(labelSign m i : ℝ)| = 1 := by exact_mod_cast abs_labelSign m i
        change |(labelSign m i : ℝ) * ((ω (a i * (k + H + n i)) : ℝ) / 2 ^ (k + H))| ≤ _
        rw [show a i * (k + H + n i) = y + patternShift m P i (k + H) from he, abs_mul, hs, one_mul,
          abs_of_nonneg (by positivity), Nat.add_comm k H, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (omega_le_argument _).trans (hB i (H + k))
      _ = _ := by simp [card_patternLabel, nsmul_eq_mul, mul_assoc]
  have hgeom : Summable (fun k : ℕ ↦ (36 : ℝ) ^ m * (B : ℝ) *
      (((H : ℝ) + k + 1) / 2 ^ (H + k))) :=
    (hasSum_linear_div_two_pow H).summable.mul_left _
  have hnodes := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hfabs hgeom
  have hnorm : Summable (fun k : ℕ ↦ ‖f (k + H)‖) := by
    simpa only [Real.norm_eq_abs] using hnodes
  have hsumabs : |∑' k : ℕ, f (k + H)| ≤ ∑' k : ℕ, |f (k + H)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  have hterm := hsumabs.trans (hnodes.tsum_le_tsum hfabs hgeom)
  rw [tsum_mul_left, (hasSum_linear_div_two_pow H).tsum_eq] at hterm
  nlinarith only [mul_le_mul_of_nonneg_left hterm (show 0 ≤ 2 * Real.pi * q by positivity)]

end ErdosSwarm.Erdos69
