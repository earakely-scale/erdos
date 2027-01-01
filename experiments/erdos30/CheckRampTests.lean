import ErdosSwarm
/-! Root import tests for the finite smoothing bound. -/
open ErdosSwarm.Erdos30 Finset

example  (m n : ℕ) (hn : 0 < n) :
    let H := m+n
    ∃ f g h : ℕ → ℝ, (∀ i ≥ H, f i = 0) ∧ (∑ i ∈ range H, f i ^ 2 ≤ H) ∧
      (∀ i ≥ H, g i = 0) ∧ (∀ i ≥ H, h i = 0) ∧
      (∀ i < m, g i = (H : ℝ) - n/3 - i) ∧
      (∀ i < m, h i = (H : ℝ) - (n-1)/3 - i) ∧
      (∀ i, 2*g i = ((n : ℝ)+1)*f i + (∑ j ∈ range n, 2*g (i+1+j))/n) ∧
      (∀ i, 2*h i = ((↑(n+1 : ℕ) : ℝ)+1)*f i +
        (∑ j ∈ range (n+1), 2*h (i+1+j))/(↑(n+1 : ℕ) : ℝ)) :=
  exists_ramp_tests m n hn

#print axioms exists_ramp_tests


example (m : ℕ) :
    ∃ f g h : ℕ → ℝ, (∀ i ≥ m+1, f i = 0) ∧
      (∀ i, 2*g i = 2*f i + 2*g (i+1)) ∧
      (∀ i, 2*h i = 3*f i + h (i+1) + h (i+2)) := by
  obtain ⟨f,g,h,hf,_,_,_,_,_,hg,hh⟩ := exists_ramp_tests m 1 (by decide)
  refine ⟨f,g,h,hf,?_,?_⟩
  · intro i
    have he := hg i
    norm_num at he
    exact he
  · intro i
    have he := hh i
    norm_num [sum_range_succ] at he
    linarith

example : ∃ f : ℕ → ℝ, ∀ i ≥ 1, f i = 0 := by
  obtain ⟨f,_,_,hf,_⟩ := exists_ramp_tests 0 1 (by decide)
  exact ⟨f,hf⟩
