import ErdosSwarm

/-! The cosine test on arbitrary real vectors, including the empty vector. -/

open Finset Real ErdosSwarm.Erdos28

example (m : ℕ) (w : ℕ → ℝ) :
    π * (∑ i ∈ range m, ∑ j ∈ range m, if i+j < m then w i * w j else 0) ≤
      2 * (m+1 : ℝ) * ∑ i ∈ range m, (w i)^2 :=
  cosine_triangle_le m w

example (w : ℕ → ℝ) :
    π * (∑ i ∈ range 0, ∑ j ∈ range 0, if i+j < 0 then w i * w j else 0) ≤
      2 * (0+1 : ℝ) * ∑ i ∈ range 0, (w i)^2 := by
  simpa only [Nat.cast_zero] using cosine_triangle_le 0 w

#print axioms cosine_triangle_le
