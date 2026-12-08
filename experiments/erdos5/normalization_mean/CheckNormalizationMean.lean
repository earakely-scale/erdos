import ErdosSwarm

/-! Root-import checks for the average difference between the two prime-gap normalizations. -/

open ErdosSwarm.Erdos5 Filter Finset
open scoped NNReal Topology

example :
    Tendsto (fun N : ℕ => (∑ n ∈ range N,
      |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|) / (N : ℝ)) atTop (𝓝 0) :=
  tendsto_mean_abs_primeNormalizedGap_sub

example (ε : ℝ) (hε : 0 < ε) :
    Set.HasDensity {n : ℕ | ε ≤ |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|} 0 :=
  hasDensity_zero_abs_primeNormalizedGap_sub hε

example {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, f (primeNormalizedGap n)) / (N : ℝ) -
      (∑ n ∈ range N, f (_root_.Erdos5.normalizedGap n)) / (N : ℝ)) atTop (𝓝 0) :=
  tendsto_lipschitz_gapMean_sub hf

example {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    Tendsto (fun N : ℕ => ((∑ n ∈ range N, f (primeNormalizedGap n)) -
      ∑ n ∈ range N, f (_root_.Erdos5.normalizedGap n)) / (N : ℝ)) atTop (𝓝 0) := by
  simpa only [sub_div] using tendsto_lipschitz_gapMean_sub hf

-- The identity test compares the untruncated first moments.
example :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, primeNormalizedGap n) / (N : ℝ) -
      normalizedGapMean N) atTop (𝓝 0) := by
  simpa only [id_eq, normalizedGapMean] using
    (tendsto_lipschitz_gapMean_sub (f := id) (K := 1) LipschitzWith.id)

example :
    (∑ n ∈ range 0, |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|) / (0 : ℝ) = 0 := by
  simp

-- The first gap is 1, and the two denominators at index zero are log 2 and log 0.
example : 0 < |primeNormalizedGap 0 - _root_.Erdos5.normalizedGap 0| := by
  simp [primeNormalizedGap, _root_.Erdos5.normalizedGap, primeGap_zero, Nat.nth_prime_zero_eq_two,
    abs_of_pos (Real.log_pos (show (1 : ℝ) < 2 by norm_num)), Real.log_pos]

#print axioms ErdosSwarm.Erdos5.tendsto_mean_abs_primeNormalizedGap_sub
#print axioms ErdosSwarm.Erdos5.hasDensity_zero_abs_primeNormalizedGap_sub
#print axioms ErdosSwarm.Erdos5.tendsto_lipschitz_gapMean_sub
