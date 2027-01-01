import ErdosSwarm

/-! Check the exact table drop and a positive jump at the first boundary. -/

open ErdosSwarm.Erdos30 Finset

example {n b m : ℕ} (hn : 0 < n) (hb : b*n ≤ m)
    (hp : (n : ℝ)^3 ≤ 2^b) :
    ∃ q : ℕ → ℝ,
      (∀ j, ∑ i ∈ range n, ((i : ℝ)+1) * q (j+i) = n*((n : ℝ)+1)/2) ∧
      (∑ i ∈ range m, q i ^ 2) ≤ (m : ℝ) - (n-1)/3 + 4 ∧
      (∀ j ≥ b*n, 1 - 1/(n : ℝ) ≤ q j) ∧
      (∀ h < n, ∀ i : ℕ, 1 - (4*((h : ℝ)+1)+4*i)/n ≤ q (n-1-h) - q (n+i)) :=
  exists_ramp_table_jump hn hb hp

example : ∃ q : ℕ → ℝ, 1/2 ≤ q 7 - q 8 ∧ 0 ≤ q 6 - q 8 := by
  obtain ⟨q,_,_,_,hj⟩ := exists_ramp_table_jump (n := 8) (b := 9) (m := 72)
    (by decide) (by decide) (by norm_num)
  refine ⟨q,?_,?_⟩
  · have := hj 0 (by decide) 0
    norm_num at this
    linarith
  · have := hj 1 (by decide) 0
    norm_num at this
    linarith

#print axioms exists_ramp_table_jump
#print axioms exists_ramp_table
