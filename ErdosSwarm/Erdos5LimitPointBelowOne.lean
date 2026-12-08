import ErdosSwarm.Erdos5FrequentSmallGap
import ErdosSwarm.Erdos5PrefixMeanFrequency
import ErdosSwarm.Erdos5SieveBoundUnconditional

/-!
# Erdős #5: a limit point of `(p_(n+1) - p_n) / log n` below `1`, unconditionally

Erdős (1940) proved `liminf (p_(n+1) - p_n) / log p_n < 1`. This file proves the corresponding
statements for FC's normalization `normalizedGap n = (p_(n+1) - p_n) / log n`, with no hypotheses
and without the prime number theorem. It assembles three accepted results:

* `exists_sieveBound` (module `Erdos5SieveBoundUnconditional`): `SieveBound K` for some `K`, from
  the Selberg prime-pair bound;
* `frequently_normalizedGapMean_le` (module `Erdos5PrefixMeanFrequency`): for every `ε > 0`,
  infinitely many prefix means of the normalized gaps are at most `1 + ε`, from Chebyshev's
  factorial identity;
* `exists_mem_limitPointSet_le_one_sub_of_frequently` and
  `exists_mem_limitPointSet_lt_one_of_frequently` (module `Erdos5FrequentSmallGap`): under both
  inputs, some limit point is at most `1 - 1 / (4K)`, hence below `1`.

A limit point `x < 1` gives `normalizedGap n ≤ (x + 1) / 2` for infinitely many `n`, which is
Erdős's `liminf < 1` in FC's normalization.

Status: Lean-checked and unconditional. This solved variant is not listed in FC, so it is not a
`Results.lean` entry.
-/

open Filter Set
open scoped NNReal Topology

namespace ErdosSwarm.Erdos5

/-- **Erdős (1940), limit point form.** Some limit point of `(p_(n+1) - p_n) / log n` is
below `1`. -/
theorem exists_mem_limitPointSet_lt_one : ∃ x ∈ _root_.Erdos5.limitPointSet, x < 1 := by
  obtain ⟨K, hK⟩ := exists_sieveBound
  exact exists_mem_limitPointSet_lt_one_of_frequently hK fun _ hε =>
    frequently_normalizedGapMean_le hε

/-- The quantitative form: for some sieve constant `K > 0`, some limit point is at most
`1 - 1 / (4K)`. -/
theorem exists_sieveBound_mem_limitPointSet_le :
    ∃ K : ℝ≥0, 0 < K ∧ ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ 1 - 1 / (4 * (K : ℝ)) := by
  obtain ⟨K, hK⟩ := exists_sieveBound
  exact ⟨K, pos_iff_ne_zero.mpr (ne_zero_of_sieveBound hK),
    exists_mem_limitPointSet_le_one_sub_of_frequently hK fun _ hε =>
      frequently_normalizedGapMean_le hε⟩

/-- **Erdős (1940), liminf form.** For some `c < 1`, infinitely many `n` have
`(p_(n+1) - p_n) / log n ≤ c`. -/
theorem exists_lt_one_frequently_normalizedGap_le :
    ∃ c < (1 : ℝ), ∃ᶠ n : ℕ in atTop, _root_.Erdos5.normalizedGap n ≤ c := by
  obtain ⟨x, hx, hx1⟩ := exists_mem_limitPointSet_lt_one
  refine ⟨(x + 1) / 2, by linarith, ?_⟩
  have hx' : MapClusterPt x atTop _root_.Erdos5.normalizedGap := hx
  exact hx'.frequently (Iic_mem_nhds (by linarith))

end ErdosSwarm.Erdos5
