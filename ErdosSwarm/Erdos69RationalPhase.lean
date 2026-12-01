import ErdosSwarm.Erdos69CorrectionMean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rationality forces the averaged dilated phase close to one

The overlap correction is the only error in the phase after the common
denominator has been applied.
-/

namespace ErdosSwarm.Erdos69

open scoped ArithmeticFunction.omega

/-- The period-one complex exponential. -/
noncomputable def binaryPhase (x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * (2 * Real.pi * Complex.I))

@[simp] theorem binaryPhase_zero : binaryPhase 0 = 1 := by simp [binaryPhase]

theorem binaryPhase_add (x y : ℝ) : binaryPhase (x + y) = binaryPhase x * binaryPhase y := by
  simp only [binaryPhase, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem norm_binaryPhase (x : ℝ) : ‖binaryPhase x‖ = 1 := by
  rw [binaryPhase, Complex.norm_exp]
  simp [Complex.mul_re]

theorem binaryPhase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    binaryPhase (∑ i ∈ s, f i) = ∏ i ∈ s, binaryPhase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, binaryPhase_add, ih]

private theorem binaryPhase_eq_exp (x : ℝ) :
    binaryPhase x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold binaryPhase
  congr 1
  push_cast
  ring

theorem norm_binaryPhase_sub_le (x y : ℝ) :
    ‖binaryPhase x - binaryPhase y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : binaryPhase x - binaryPhase y = (binaryPhase (x - y) - 1) * binaryPhase y := by
    rw [sub_mul, ← binaryPhase_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_binaryPhase, mul_one, binaryPhase_eq_exp]
  calc
    _ ≤ ‖2 * Real.pi * (x - y)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

theorem four_mul_le_norm_binaryPhase_sub_one {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    4 * x ≤ ‖binaryPhase x - 1‖ := by
  rw [binaryPhase_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have h := Real.le_sin_mul (x := 2 * x) (by linarith) (by linarith)
  rw [show Real.pi / 2 * (2 * x) = (2 * Real.pi * x) / 2 by ring] at h
  linarith [le_abs_self (2 * Real.sin (2 * Real.pi * x / 2))]

private theorem norm_binaryPhase_sub_one_le_of_add_int {x y : ℝ} {z : ℤ}
    (h : x + y = z) : ‖binaryPhase x - 1‖ ≤ 2 * Real.pi * |y| := by
  have hx : x = (z : ℝ) - y := eq_sub_of_add_eq h
  have he : binaryPhase x = Complex.exp (Complex.I * ((-(2 * Real.pi * y) : ℝ) : ℂ)) := by
    rw [binaryPhase, hx, Complex.ofReal_sub, Complex.ofReal_intCast, sub_mul, sub_eq_add_neg,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    congr 1
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ‖-(2 * Real.pi * y)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

/-- Signed combination of rescaled tails evaluated after dilation. -/
noncomputable def signedDilatedTail {ι : Type*} [Fintype ι]
    (c : ι → ℤ) (a n : ι → ℕ) : ℝ :=
  ∑ i, (c i : ℝ) * binaryTail (fun k ↦ (ω (a i * k) : ℤ)) (n i)

/-- A single phase is within the sum of the overlap errors of one. -/
theorem norm_dilatedPhase_sub_one_le {ι : Type*} [Fintype ι] {q : ℕ}
    (htail : ∀ m : ℕ, ∃ z : ℤ, (q : ℝ) * binaryTail (fun k ↦ (ω k : ℤ)) m = z)
    (c : ι → ℤ) (a n : ι → ℕ) (hc : ∀ i, |c i| ≤ 1)
    (ha : ∀ i, a i ≠ 0) (hn : ∀ i, n i ≠ 0) :
    ‖binaryPhase ((q : ℝ) * signedDilatedTail c a n) - 1‖ ≤
      2 * Real.pi * (q : ℝ) * ∑ i, overlapTail (a i) (n i) := by
  let f (i : ι) := binaryTail (fun k ↦ (ω (a i * k) : ℤ)) (n i)
  let g (i : ι) := overlapTail (a i) (n i)
  have hz' (i : ι) : ∃ z : ℤ, (q : ℝ) * (f i + g i) = z :=
    corrected_dilated_binaryTail_integral htail (ha i) (hn i)
  choose z hz using hz'
  have hsum :
      (q : ℝ) * signedDilatedTail c a n + (q : ℝ) * (∑ i, (c i : ℝ) * g i) =
        ((∑ i, c i * z i : ℤ) : ℝ) := by
    change (q : ℝ) * (∑ i, (c i : ℝ) * f i) + (q : ℝ) * (∑ i, (c i : ℝ) * g i) = _
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add, mul_left_comm, hz i]
  have habs : |∑ i, (c i : ℝ) * g i| ≤ ∑ i, g i := calc
    _ ≤ ∑ i, |(c i : ℝ) * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, g i := by
      apply Finset.sum_le_sum
      intro i _
      have hg : 0 ≤ g i := tsum_nonneg (fun _ ↦ by positivity)
      have hcR : |(c i : ℝ)| ≤ 1 := by exact_mod_cast hc i
      rw [abs_mul, abs_of_nonneg hg]
      simpa using mul_le_mul_of_nonneg_right hcR hg
  calc
    _ ≤ 2 * Real.pi * |(q : ℝ) * ∑ i, (c i : ℝ) * g i| :=
      norm_binaryPhase_sub_one_le_of_add_int hsum
    _ = 2 * Real.pi * (q : ℝ) * |∑ i, (c i : ℝ) * g i| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ q)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left habs (by positivity)

/-- Rationality bounds the average phase by averaged overlap errors. -/
theorem norm_average_dilatedPhase_sub_one_le {ι : Type*} [Fintype ι] {q M : ℕ}
    (htail : ∀ m : ℕ, ∃ z : ℤ, (q : ℝ) * binaryTail (fun k ↦ (ω k : ℤ)) m = z)
    (c : ι → ℤ) (a b d : ι → ℕ) (hc : ∀ i, |c i| ≤ 1)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, 0 < b i)
    (hd : ∀ i, (a i).Coprime (d i)) (hM : 0 < M) :
    ‖(∑ t ∈ Finset.range M, binaryPhase ((q : ℝ) *
      signedDilatedTail c a (fun i ↦ b i + d i * t))) / (M : ℂ) - 1‖ ≤
      (2 * Real.pi * q * ∑ i, 2 * ∑ p ∈ (a i).primeFactors, ((M : ℝ) / p + 1)) / M := by
  let g (t : ℕ) := binaryPhase ((q : ℝ) * signedDilatedTail c a (fun i ↦ b i + d i * t))
  have hshift :
      (∑ t ∈ Finset.range M, g t) / (M : ℂ) - 1 =
        (∑ t ∈ Finset.range M, (g t - 1)) / (M : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  change ‖(∑ t ∈ Finset.range M, g t) / (M : ℂ) - 1‖ ≤ _
  rw [hshift, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ t ∈ Finset.range M, ‖g t - 1‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.range M, (2 * Real.pi * q) *
        ∑ i, overlapTail (a i) (b i + d i * t) := by
      apply Finset.sum_le_sum
      intro t _
      exact norm_dilatedPhase_sub_one_le htail c a _ hc ha (fun i ↦ by have := hb i; omega)
    _ = (2 * Real.pi * q) *
        ∑ i, ∑ t ∈ Finset.range M, overlapTail (a i) (b i + d i * t) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun i _ ↦ sum_overlapTail_le (hb i) (hd i)

end ErdosSwarm.Erdos69
