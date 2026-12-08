import ErdosSwarm

/-! Close the FC Erdős–Ricci statement through the Results entry and state the sieve bound. -/

open scoped NNReal
open ErdosSwarm.Erdos5

namespace CheckSieveBoundUnconditional

-- The literal FC statement `erdos_5.variants.erdos_ricci`, closed by the Results entry.
example : 0 < MeasureTheory.volume _root_.Erdos5.limitPointSet :=
  ErdosSwarm.Results.erdos_5_variants_erdos_ricci

example : type_of% @_root_.Erdos5.erdos_5.variants.erdos_ricci :=
  ErdosSwarm.Results.erdos_5_variants_erdos_ricci

-- The sieve hypothesis of `Erdos5SieveRicci`, with no hypotheses.
example : ∃ K : ℝ≥0, SieveBound K := exists_sieveBound

#print axioms ErdosSwarm.Results.erdos_5_variants_erdos_ricci
#print axioms exists_sieveBound

end CheckSieveBoundUnconditional
