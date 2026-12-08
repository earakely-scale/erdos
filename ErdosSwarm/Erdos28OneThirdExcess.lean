import ErdosSwarm.Erdos28ExcessMeshLimit

/-!
# One third of weighted representation excess in Erdős problem 28

At shift `1/3`, multiply the squared endpoint bounds for multiplicities
`1, 2, 3` by the mesh size `144`. They become `2j+48`, `3j+24` and
`4j+16`. Their minimum uses multiplicity three up to endpoint eight,
two up to endpoint twenty-four and one thereafter, with ties at the switches.
Rounding the square roots upwards gives the rational staircase below.
Its area is strictly below two. For every `A` with cofinite `A + A`, the
multiplicity mesh criterion therefore gives `representationExcessMass A X ≥ X/3`
for all sufficiently large `X`.
-/

namespace ErdosSwarm.Erdos28

open Filter Finset Real
open scoped Pointwise

/-- For a positive mesh index, the ceiling of a thousand times the square
root of the smallest of the three squared bounds. The empty prefix has height zero. -/
def oneThirdMeshNumerator (j : ℕ) : ℕ :=
  if j = 0 then 0 else
    (1000000 * min (2 * j + 48) (min (3 * j + 24) (4 * j + 16)) - 1).sqrt + 1

private theorem oneThirdMeshNumerator_mono : Monotone oneThirdMeshNumerator := by
  intro i j hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [oneThirdMeshNumerator]
  · simp only [oneThirdMeshNumerator, if_neg hi.ne', if_neg (hi.trans_le hij).ne']
    gcongr

/-- Rational upper endpoints for the 144-block mesh at shift `1/3`. -/
noncomputable def oneThirdMeshProfile (j : ℕ) : ℝ := (oneThirdMeshNumerator j : ℝ) / 12000

theorem oneThirdMeshProfile_mono : Monotone oneThirdMeshProfile := by
  intro i j hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (oneThirdMeshNumerator_mono hij)) (by norm_num)

@[simp] theorem oneThirdMeshProfile_zero : oneThirdMeshProfile 0 = 0 := by
  simp [oneThirdMeshProfile, oneThirdMeshNumerator]

/-- At each positive endpoint, one of the first three difference
multiplicities fits below the rounded profile. -/
theorem oneThirdMeshProfile_endpoint {j : ℕ} (hj : 0 < j) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
      ((k : ℝ) + 1) * j / 144 + (1 / 3 : ℝ) / k ≤ oneThirdMeshProfile j ^ 2 := by
  have hs : 1000000 * min (2 * j + 48) (min (3 * j + 24) (4 * j + 16))
      ≤ oneThirdMeshNumerator j ^ 2 := by
    rw [oneThirdMeshNumerator, if_neg hj.ne']
    exact le_trans (by omega) (Nat.succ_le_succ_sqrt' _)
  have hmin : min (2 * (j : ℝ) + 48) (min (3 * j + 24) (4 * j + 16))
      ≤ (oneThirdMeshNumerator j : ℝ) ^ 2 / 1000000 := by
    apply (le_div_iff₀ (by norm_num)).mpr
    rw [mul_comm]
    exact_mod_cast hs
  simp only [min_le_iff] at hmin
  rcases hmin with h | h | h
  · refine ⟨1, by decide, by decide, ?_⟩
    dsimp [oneThirdMeshProfile]
    linarith only [h]
  · refine ⟨2, by decide, by decide, ?_⟩
    dsimp [oneThirdMeshProfile]
    linarith only [h]
  · refine ⟨3, by decide, by decide, ?_⟩
    dsimp [oneThirdMeshProfile]
    linarith only [h]

/-- Exact area of the rounded staircase. The unscaled integer sum is 287887425. -/
theorem oneThirdMeshProfile_sum : prefixMeshSum 144 oneThirdMeshProfile = 3838499 / 1920000 := by
  have hsum : ∑ j ∈ range 144, (oneThirdMeshNumerator (j + 1) - oneThirdMeshNumerator j) *
      oneThirdMeshNumerator (144 - j) = 287887425 := by decide +kernel
  calc
    prefixMeshSum 144 oneThirdMeshProfile = 287887425 / 144000000 := by
      unfold prefixMeshSum oneThirdMeshProfile
      have hc := congrArg (fun n : ℕ => (n : ℝ)) hsum
      push_cast [Nat.cast_sub (oneThirdMeshNumerator_mono (Nat.le_succ _))] at hc
      conv_rhs => rw [← hc, div_eq_mul_inv, Finset.sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    _ = 3838499 / 1920000 := by norm_num

/-- If `A + A` is cofinite, its weighted representation excess below `X`
is at least `X/3` for all sufficiently large `X`. -/
theorem eventually_one_third_le_excessMass_div (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, 1 / 3 ≤ (representationExcessMass A X : ℝ) / X := by
  refine eventually_le_excessMass_div_of_multiplicity_mesh A hA (by decide : 0 < 144) (by norm_num) ?_
    (oneThirdMeshProfile_sum.trans_lt (by norm_num))
  refine ⟨oneThirdMeshProfile_mono, oneThirdMeshProfile_zero, fun _ hj _ => ?_⟩
  obtain ⟨k, hk, _, hbound⟩ := oneThirdMeshProfile_endpoint hj
  exact ⟨k, hk, hbound⟩

/-- The single-slope limiting coefficient exceeds two at shift `1/3`, since
`√(7/9) > 22/25` and `arcsin (3/4) > 21/25`. -/
theorem two_lt_excessMeshLimit_one_third : 2 < excessMeshLimit (1 / 3) := by
  have ha : (21 / 25 : ℝ) < arcsin (3 / 4) := by
    apply (lt_arcsin_iff_sin_lt (by constructor <;> linarith [pi_gt_three])
      (by constructor <;> norm_num)).mpr
    have hs := le_of_abs_le (sin_bound (x := 21 / 25) (by norm_num))
    norm_num at hs
    linarith only [hs]
  have hr : (22 / 25 : ℝ) < √((1 / 3) * (1 / 3 + 2)) :=
    lt_sqrt_of_sq_lt (by norm_num)
  unfold excessMeshLimit
  norm_num at ha hr ⊢
  linarith only [ha, hr]

end ErdosSwarm.Erdos28
