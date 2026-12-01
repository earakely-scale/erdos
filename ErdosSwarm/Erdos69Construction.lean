import ErdosSwarm.Erdos69CRT
import ErdosSwarm.Erdos69Labels
import ErdosSwarm.Erdos69Rough
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Realizing the signed shifts on a progression

Assign a distinct rough dilation to each label and impose the affine offsets
as simultaneous congruences. The first six directions per block then cancel
for the resulting dilated prime-factor counts.
-/

namespace ErdosSwarm.Erdos69

open scoped ArithmeticFunction.omega

/-- The dilation associated with a label at cutoff `P`. -/
def patternDilation (m P : ℕ) (i : PatternLabel m) : ℕ :=
  dilation P (labelDigit m i).toNat

/-- The progression residue associated with a label at cutoff `P`. -/
def patternResidue (m P : ℕ) (i : PatternLabel m) : ℕ :=
  primorial P * (labelOffset m i).toNat

theorem patternDilation_pos (m P : ℕ) (i : PatternLabel m) : 0 < patternDilation m P i :=
  dilation_pos _ _

theorem patternDilation_pairwise_coprime {m P : ℕ} (hP : 49 ^ m ≤ P) :
    Pairwise fun i j ↦ (patternDilation m P i).Coprime (patternDilation m P j) := by
  intro i j hij
  have hlt (a : PatternLabel m) : (labelDigit m a).toNat < P := by
    have ha : labelDigit m a < (P : ℤ) :=
      (labelDigit_bounds m a).2.trans_le (by exact_mod_cast hP)
    have hcast : ((labelDigit m a).toNat : ℤ) < (P : ℤ) := by
      rwa [Int.toNat_of_nonneg (labelDigit_bounds m a).1]
    exact_mod_cast hcast
  have hne : (labelDigit m i).toNat ≠ (labelDigit m j).toNat := by
    intro he
    apply hij
    apply labelDigit_injective m
    have he' : ((labelDigit m i).toNat : ℤ) = ((labelDigit m j).toNat : ℤ) :=
      congrArg (fun n : ℕ ↦ (n : ℤ)) he
    rwa [Int.toNat_of_nonneg (labelDigit_bounds m i).1,
      Int.toNat_of_nonneg (labelDigit_bounds m j).1] at he'
  exact dilation_coprime (hlt i) (hlt j) hne

theorem patternResidue_le (m P : ℕ) (i : PatternLabel m) :
    patternResidue m P i ≤ primorial P * (6 * m * 49 ^ m) := by
  apply Nat.mul_le_mul_left
  have h := (labelOffset_bounds m i).2.trans
    (mul_le_mul_of_nonneg_left (labelDigit_bounds m i).2.le (by positivity : (0 : ℤ) ≤ 6 * m))
  have h' : labelOffset m i ≤ (6 * m * 49 ^ m : ℕ) := by exact_mod_cast h
  omega

/-- A common progression on which all label residues are attained. -/
theorem exists_pattern_progression {m P : ℕ} (hP : 49 ^ m ≤ P) :
    let Q := ∏ i, patternDilation m P i
    ∃ x : ℕ, x < Q * (primorial P * (6 * m * 49 ^ m) + 2) ∧
      ∀ t i, patternResidue m P i < x + Q * t ∧
        patternDilation m P i ∣ x + Q * t - patternResidue m P i :=
  exists_divisible_progression (patternDilation m P) (patternResidue m P) _
    (patternDilation_pos m P) (patternResidue_le m P) (patternDilation_pairwise_coprime hP)

private theorem pattern_argument_eq (m P x k : ℕ) (i : PatternLabel m)
    (hx : patternResidue m P i ≤ x) (hd : patternDilation m P i ∣ x - patternResidue m P i) :
    (patternDilation m P i * (k + (x - patternResidue m P i) / patternDilation m P i) : ℕ) =
      ((x : ℤ) + k * (1 + primorial P) +
        primorial P * ((k : ℤ) * labelDigit m i - labelOffset m i)).toNat := by
  have hcast :
      (patternDilation m P i * (k + (x - patternResidue m P i) / patternDilation m P i) : ℕ) =
        (x : ℤ) + k * (1 + primorial P) +
          primorial P * ((k : ℤ) * labelDigit m i - labelOffset m i) := by
    rw [Nat.mul_add, Nat.mul_div_cancel' hd, Nat.cast_add, Nat.cast_sub hx]
    simp only [patternDilation, patternResidue, dilation, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Int.toNat_of_nonneg (labelDigit_bounds m i).1,
      Int.toNat_of_nonneg (labelOffset_bounds m i).1]
    ring
  simpa only [Int.toNat_natCast] using congrArg Int.toNat hcast

/-- The initial nonconstant terms of the signed dilated combination cancel. -/
theorem signed_dilated_omega_coefficient_eq_zero {m P x k : ℕ}
    (hx : ∀ i, patternResidue m P i ≤ x)
    (hd : ∀ i, patternDilation m P i ∣ x - patternResidue m P i)
    (hk0 : 0 < k) (hk : k ≤ 6 * m) :
    (∑ i : PatternLabel m, (labelSign m i : ℝ) *
      (ω (patternDilation m P i * (k + (x - patternResidue m P i) / patternDilation m P i)) : ℝ)) = 0 := by
  have h := projectedPattern_eq_zero m (k : ℤ) (primorial P : ℤ)
    (fun z ↦ (ω z.toNat : ℝ)) ((x : ℤ) + k * (1 + primorial P))
    (by exact_mod_cast hk0) (by exact_mod_cast hk)
  unfold projectedPattern at h
  simp_rw [zsmul_eq_mul] at h
  simp_rw [pattern_argument_eq m P x k _ (hx _) (hd _)]
  exact h

end ErdosSwarm.Erdos69
