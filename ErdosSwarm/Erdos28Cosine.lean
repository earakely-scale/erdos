import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# A cosine bound for ordered pairs below a cutoff

The positive vector with entries cos((i+1)θ) majorizes the row sums
of the triangle i+j < m applied to this vector, after scaling by θ.
Apply the inequality between arithmetic and geometric means to each
pair using the two entries as weights.
-/

namespace ErdosSwarm.Erdos28

open Finset Real

private theorem cosine_step {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hu : x+t < π/2) :
    t * cos (x+t) ≤ sin (x+t) - sin x := by
  have ht' : t < π/2 := by linarith
  have c := cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],ht'⟩)
  have c' := cos_pos_of_mem_Ioo (show x+t ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],hu⟩)
  have h := le_tan ht.le ht'
  rw [tan_eq_sin_div_cos,le_div_iff₀ c] at h
  have s := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  have e := sin_sub (x+t) t
  rw [add_sub_cancel_right] at e
  apply le_of_mul_le_mul_right _ c
  nlinarith only [e,mul_le_mul_of_nonneg_right h c'.le,
    mul_le_mul_of_nonneg_left (cos_le_one t) s]

private theorem cosine_row {m : ℕ} {t : ℝ} (ht : 0 < t) (he : (m+1 : ℝ)*t = π/2)
    (i : ℕ) (hi : i < m) :
    t * ∑ j ∈ range m, (if i+j < m then cos ((j+1 : ℝ)*t) else 0) ≤ cos ((i+1 : ℝ)*t) := by
  have hf : (range m).filter (fun j => i+j < m) = range (m-i) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,hf,mul_sum]
  calc
    _ ≤ ∑ j ∈ range (m-i), (sin (↑(j+1 : ℕ)*t) - sin ((j : ℝ)*t)) := by
      apply sum_le_sum
      intro j hj
      have hjm : (j : ℝ) < m := by exact_mod_cast (mem_range.mp hj).trans_le (Nat.sub_le m i)
      push_cast
      rw [add_mul,one_mul]
      exact cosine_step (by positivity) ht (by nlinarith)
    _ = sin ((m-i : ℕ)*t) := by rw [sum_range_sub (fun j : ℕ => sin ((j : ℝ)*t))]; simp
    _ = _ := by
      rw [Nat.cast_sub hi.le,← cos_pi_div_two_sub]
      congr 1
      linarith

/-- The quadratic form of the triangle i+j < m on arbitrary real weights. -/
theorem cosine_triangle_le (m : ℕ) (w : ℕ → ℝ) :
    π * (∑ i ∈ range m, ∑ j ∈ range m, if i+j < m then w i * w j else 0) ≤
      2 * (m+1 : ℝ) * ∑ i ∈ range m, (w i)^2 := by
  let t := π / (2 * (m+1 : ℝ))
  have ht : 0 < t := by unfold t; positivity
  have he : (m+1 : ℝ)*t = π/2 := by unfold t; field_simp
  let v (i : ℕ) := cos ((i+1 : ℝ)*t)
  have pos (i : ℕ) (hi : i ∈ range m) : 0 < v i := by
    have h : (i : ℝ) < m := by exact_mod_cast mem_range.mp hi
    apply cos_pos_of_mem_Ioo
    constructor
    · linarith [show 0 < (i+1 : ℝ)*t by positivity,pi_pos]
    · nlinarith
  let f (i j : ℕ) := w i ^ 2 / v i * (if i+j < m then v j else 0)
  have row (i : ℕ) (hi : i ∈ range m) :
      t * (∑ j ∈ range m, f i j) ≤ w i ^ 2 := by
    unfold f
    rw [← mul_sum,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (cosine_row ht he i (mem_range.mp hi))
      (div_nonneg (sq_nonneg (w i)) (pos i hi).le)).trans_eq
        (div_mul_cancel₀ _ (pos i hi).ne')
  have point (i : ℕ) (hi : i ∈ range m) (j : ℕ) (hj : j ∈ range m) :
      2 * (if i+j < m then w i * w j else 0) ≤ f i j + f j i := by
    unfold f
    rw [Nat.add_comm j i]
    split
    · have := pos i hi
      have := pos j hj
      field_simp
      nlinarith only [sq_nonneg (w i * v j - w j * v i)]
    · simp
  let q := ∑ i ∈ range m, ∑ j ∈ range m, if i+j < m then w i * w j else 0
  have h : 2 * q ≤ 2 * ∑ i ∈ range m, ∑ j ∈ range m, f i j := by
    have e := sum_le_sum (s := range m) fun i hi =>
      sum_le_sum (s := range m) (point i hi)
    simp only [← mul_sum, sum_add_distrib] at e
    rw [sum_comm (f := fun i j => f j i),← two_mul] at e
    exact e
  have b := sum_le_sum (s := range m) row
  rw [← mul_sum] at b
  change π * q ≤ _
  rw [← div_le_iff₀' (by positivity : 0 < 2 * (m+1 : ℝ)),mul_div_right_comm]
  change t * q ≤ _
  linarith only [b,mul_le_mul_of_nonneg_left h ht.le]

end ErdosSwarm.Erdos28
