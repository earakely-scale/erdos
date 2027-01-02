import ErdosSwarm

/-! Retained Hardy term, including the empty tail and the unshifted case. -/

open Finset ErdosSwarm.Erdos39

example (b : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m)
    {U K : ℝ} (hu : 0 ≤ U) (hk : 1 ≤ K) (hs : K * n ≤ n + U + 1) :
    (4 - 2 / K) * ((∑ j ∈ range n, b j) ^ 2 / n) +
      (∑ i ∈ Ico n m, (∑ j ∈ range i, b j) ^ 2 / (i + U + 2 : ℝ) ^ 2) ≤
      4 * ∑ i ∈ range m, b i ^ 2 :=
  hardy_prefix_peak b hnm hu hk hs

example (b : ℕ → ℝ) (n : ℕ) :
    3 * ((∑ j ∈ range n, b j) ^ 2 / n) ≤ 4 * ∑ i ∈ range n, b i ^ 2 := by
  have hresult := hardy_prefix_peak b (le_refl n) (U := n) (K := 2)
    (by positivity) (by norm_num) (by linarith)
  norm_num at hresult
  exact hresult

example (b : ℕ → ℝ) {n m : ℕ} (h : n ≤ m) :
    2 * ((∑ j ∈ range n, b j) ^ 2 / n) +
      (∑ i ∈ Ico n m, (∑ j ∈ range i, b j) ^ 2 / (i + 2 : ℝ) ^ 2) ≤
      4 * ∑ i ∈ range m, b i ^ 2 := by
  have hresult := hardy_prefix_peak b h (U := 0) (K := 1) le_rfl le_rfl (by linarith)
  norm_num at hresult
  exact hresult

#print axioms hardy_prefix_peak
