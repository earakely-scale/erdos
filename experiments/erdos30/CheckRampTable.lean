import ErdosSwarm

/-! Exact covering, a unit ramp and the first admissible two-step tail. -/

open ErdosSwarm.Erdos30 Finset

example {n b m : ℕ} (hn : 0 < n) (hb : b*n ≤ m)
    (hp : (n : ℝ)^3 ≤ 2^b) :
    ∃ q : ℕ → ℝ,
      (∀ j, ∑ i ∈ range n, ((i : ℝ)+1) * q (j+i) = n*((n : ℝ)+1)/2) ∧
      (∑ i ∈ range m, q i ^ 2) ≤ (m : ℝ) - (n-1)/3 + 4 ∧
      (∀ j ≥ b*n, 1 - 1/(n : ℝ) ≤ q j) :=
  exists_ramp_table hn hb hp

example : ∃ q : ℕ → ℝ, ∀ i, q i = 1 := by
  obtain ⟨q,hq,_,_⟩ := exists_ramp_table (n := 1) (b := 0) (m := 0)
    (by decide) (by decide) (by norm_num)
  exact ⟨q,fun i => by simpa using hq i⟩

example : ∃ q : ℕ → ℝ, (∀ j, q j + 2*q (j+1) = 3) ∧
    (∀ j ≥ 6, 1/2 ≤ q j) := by
  obtain ⟨q,hq,_,ht⟩ := exists_ramp_table (n := 2) (b := 3) (m := 6)
    (by decide) (by decide) (by norm_num)
  refine ⟨q,fun i => ?_,fun j hj => ?_⟩
  · have := hq i
    norm_num [sum_range_succ] at this
    linarith
  · have := ht j hj
    norm_num at this
    linarith

#print axioms exists_ramp_table
