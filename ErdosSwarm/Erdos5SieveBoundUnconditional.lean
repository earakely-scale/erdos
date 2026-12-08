import ErdosSwarm.Erdos5PrimePairSelberg

/-!
# Erdős #5: the sieve hypothesis holds unconditionally

`ErdosSwarm.Erdos5SieveRicci` and the later small-gap files take `SieveBound K` as a hypothesis.
`exists_sieveBound_of_primePairBound` (`Erdos5PrimePairSieve`) reduces it to a fixed-shift
prime-pair bound with a weight whose window sums are `O(L + log (H + L))`. Both inputs are now
proved for the singular-series weight `primePairWeight`:

* `windowSumBound_primePairWeight : WindowSumBound primePairWeight 6 3`;
* `primePairBound_primePairWeight : PrimePairBound primePairWeight 80001` (Selberg sieve).

So `exists_sieveBound : ∃ K : ℝ≥0, SieveBound K` holds with no hypotheses.
-/

open scoped NNReal

namespace ErdosSwarm.Erdos5

/-- The sieve hypothesis of `Erdos5SieveRicci` holds for some constant `K`, unconditionally. -/
theorem exists_sieveBound : ∃ K : ℝ≥0, SieveBound K :=
  exists_sieveBound_of_primePairBound (by norm_num) (by norm_num) (by norm_num)
    windowSumBound_primePairWeight primePairBound_primePairWeight

end ErdosSwarm.Erdos5
