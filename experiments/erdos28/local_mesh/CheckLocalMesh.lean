import ErdosSwarm

/-! # Root-import checks for dense endpoints of the Erdős 28 mesh -/

open ErdosSwarm.Erdos28 Filter
open scoped Pointwise

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {q m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : c * Real.sqrt q * Real.sqrt m + 2 * ((A + A)ᶜ.ncard : ℝ) <
      (2 * (q : ℝ) - c ^ 2 * meshCoeff q) * m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
      c * Real.sqrt (j * m : ℕ) < ((A ∩ Set.Iio (j * m)).ncard : ℝ) :=
  exists_prefixCount_gt_of_mesh_margin A hA hc h

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c)
    (h : c ^ 2 * meshCoeff q < 2 * (q : ℝ)) :
    ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
      c * Real.sqrt (j * m : ℕ) < ((A ∩ Set.Iio (j * m)).ncard : ℝ) :=
  eventually_exists_prefixCount_gt_of_mesh A hA hq hc h

example {c : ℝ} (hc : 0 ≤ c) (hcπ : c < Real.sqrt (8 / Real.pi)) :
    ∃ q : ℕ, 0 < q ∧ ∀ A : Set ℕ, (A + A)ᶜ.Finite →
      ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
        c * Real.sqrt (j * m : ℕ) < ((A ∩ Set.Iio (j * m)).ncard : ℝ) :=
  exists_mesh_eventually_prefixCount_gt_of_lt_sqrt hc hcπ

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧
      (3 / 2 : ℝ) * Real.sqrt (j * m : ℕ) < ((A ∩ Set.Iio (j * m)).ncard : ℝ) :=
  eventually_exists_three_halves_prefixCount A hA

-- At q = 1 the only candidate is the right endpoint m itself.
example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : c * Real.sqrt m + 2 * ((A + A)ᶜ.ncard : ℝ) < (2 - c ^ 2) * m) :
    c * Real.sqrt m < ((A ∩ Set.Iio m).ncard : ℝ) := by
  have h₁ : meshCoeff 1 = 1 := by norm_num [meshCoeff, Finset.sum_range_succ]
  obtain ⟨j, hj, hj', hcount⟩ := exists_prefixCount_gt_of_mesh_margin A hA
    (q := 1) (m := m) hc (by simpa [h₁] using h)
  have hj₁ : j = 1 := by omega
  simpa [hj₁, prefixCount] using hcount

-- At m = 0 both terms involving the width vanish and the exception term is nonnegative.
example (A : Set ℕ) (q : ℕ) (c : ℝ) :
    ¬ (c * Real.sqrt q * Real.sqrt 0 + 2 * ((A + A)ᶜ.ncard : ℝ) <
      (2 * (q : ℝ) - c ^ 2 * meshCoeff q) * 0) := by simp

private theorem three_mesh_deficit_bounds :
    (69731 : ℝ) / 1000000 < 6 - (3 / 2 : ℝ) ^ 2 * meshCoeff 3 ∧
    6 - (3 / 2 : ℝ) ^ 2 * meshCoeff 3 < (69734 : ℝ) / 1000000 := by
  rw [meshCoeff_three]
  have h₂lo : (14142135 : ℝ) / 10000000 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h₂hi : Real.sqrt 2 < (14142136 : ℝ) / 10000000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h₃lo : (17320508 : ℝ) / 10000000 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h₃hi : Real.sqrt 3 < (17320509 : ℝ) / 10000000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

-- For zero exceptions the strict three-block margin fails at 1388.
example : ¬ ((3 / 2 : ℝ) * Real.sqrt 3 * Real.sqrt 1388 <
    (6 - (3 / 2 : ℝ) ^ 2 * meshCoeff 3) * 1388) := by
  rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hs : (64529 : ℝ) / 1000 < Real.sqrt 4164 := Real.lt_sqrt_of_sq_lt (by norm_num)
  norm_num
  linarith [three_mesh_deficit_bounds.2]

-- At width 1389 the same margin forces a dense prefix at 1389, 2778 or 4167.
example (A : Set ℕ) (hfull : A + A = Set.univ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧
      (3 / 2 : ℝ) * Real.sqrt (j * 1389 : ℕ) < ((A ∩ Set.Iio (j * 1389)).ncard : ℝ) := by
  have hA : (A + A)ᶜ.Finite := by simp [hfull]
  apply exists_prefixCount_gt_of_mesh_margin A hA (by norm_num)
  simp only [hfull, Set.compl_univ, Set.ncard_empty, Nat.cast_zero, mul_zero, add_zero,
    Nat.cast_ofNat]
  rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hs : Real.sqrt 4167 < (64553 : ℝ) / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  norm_num
  linarith [three_mesh_deficit_bounds.1]

#print axioms exists_prefixCount_gt_of_mesh_margin
#print axioms eventually_exists_prefixCount_gt_of_mesh
#print axioms exists_mesh_eventually_prefixCount_gt_of_lt_sqrt
#print axioms meshCoeff_three
#print axioms eventually_exists_three_halves_prefixCount
