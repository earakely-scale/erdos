import ErdosSwarm

/-! Root-only fixture for `ErdosSwarm.Erdos5LimitPointBelowOne`: Erdős (1940) in FC's
normalization, unconditionally. Restates the three exported statements over FC's
`Erdos5.limitPointSet` and `Erdos5.normalizedGap`, writes them out down to `MapClusterPt`,
sequences and `primeGap n / log n`, derives `0 ≤ x < 1` for the witness via FC's
`limitPointSet_subset_Ici`, and records the literal `liminf < 1`. -/

open Filter Set
open scoped NNReal Topology
open ErdosSwarm.Erdos5

namespace CheckLimitPointBelowOne

-- 1. Some limit point of `(p_(n+1) - p_n) / log n` is below `1`.
example : ∃ x ∈ Erdos5.limitPointSet, x < 1 := exists_mem_limitPointSet_lt_one

-- 1, written out: `0 ≤ x < 1` (via FC `limitPointSet_subset_Ici`), `x` is a cluster point of
-- FC's `normalizedGap`, and `x` is the limit along a strictly increasing index sequence.
example : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ MapClusterPt x atTop Erdos5.normalizedGap ∧
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 x) := by
  obtain ⟨x, hx, hx1⟩ := exists_mem_limitPointSet_lt_one
  exact ⟨x, Erdos5.limitPointSet_subset_Ici hx, hx1, hx, (Erdos5.mem_limitPointSet_iff x).1 hx⟩

-- 1, with `normalizedGap` unfolded to `(p_(n+1) - p_n) / log n`.
example : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
    Tendsto (fun i => ((Nat.nth Nat.Prime (n i + 1) - Nat.nth Nat.Prime (n i) : ℕ) : ℝ) /
      Real.log (n i)) atTop (𝓝 x) := by
  obtain ⟨x, hx, hx1⟩ := exists_mem_limitPointSet_lt_one
  exact ⟨x, Erdos5.limitPointSet_subset_Ici hx, hx1, (Erdos5.mem_limitPointSet_iff x).1 hx⟩

-- 2. For some sieve constant `K > 0`, some limit point is at most `1 - 1 / (4K)`; it lies in
-- `[0, 1)`.
example : ∃ K : ℝ≥0, 0 < K ∧ ∃ x ∈ Erdos5.limitPointSet, x ≤ 1 - 1 / (4 * (K : ℝ)) :=
  exists_sieveBound_mem_limitPointSet_le

example : ∃ K : ℝ≥0, 0 < K ∧ ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 - 1 / (4 * (K : ℝ)) ∧ x < 1 ∧
    MapClusterPt x atTop Erdos5.normalizedGap := by
  obtain ⟨K, hK, x, hx, hle⟩ := exists_sieveBound_mem_limitPointSet_le
  have h4 : 0 < 1 / (4 * (K : ℝ)) := by
    have : (0 : ℝ) < K := hK
    positivity
  exact ⟨K, hK, x, Erdos5.limitPointSet_subset_Ici hx, hle, by linarith, hx⟩

-- 3. Erdős's liminf form: for some `c < 1`, infinitely many `n` have `normalizedGap n ≤ c`.
example : ∃ c < (1 : ℝ), ∃ᶠ n : ℕ in atTop, Erdos5.normalizedGap n ≤ c :=
  exists_lt_one_frequently_normalizedGap_le

-- 3, as arbitrarily late witnesses for `(p_(n+1) - p_n) / log n ≤ c`.
example : ∃ c < (1 : ℝ), ∀ B : ℕ, ∃ n ≥ B,
    ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) / Real.log n ≤ c := by
  obtain ⟨c, hc, h⟩ := exists_lt_one_frequently_normalizedGap_le
  exact ⟨c, hc, frequently_atTop.mp h⟩

-- 3, as the literal `liminf (p_(n+1) - p_n) / log n < 1` (the gaps are bounded below by `0`).
example : liminf Erdos5.normalizedGap atTop < 1 := by
  obtain ⟨c, hc, h⟩ := exists_lt_one_frequently_normalizedGap_le
  exact (liminf_le_of_frequently_le h
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall Erdos5.normalizedGap_nonneg))).trans_lt hc

end CheckLimitPointBelowOne

#print axioms exists_mem_limitPointSet_lt_one
#print axioms exists_sieveBound_mem_limitPointSet_le
#print axioms exists_lt_one_frequently_normalizedGap_le
