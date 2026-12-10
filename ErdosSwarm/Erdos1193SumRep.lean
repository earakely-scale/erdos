import FormalConjectures.ErdosProblems.«1193»

/-! # Sum representations by all natural numbers in Erdős problem 1193 -/

open AdditiveCombinatorics

namespace ErdosSwarm.Erdos1193

/-- Each first summand from zero through `n` determines a unique second summand. -/
theorem sumRep_univ : type_of% @_root_.Erdos1193.erdos_1193.variants.sumRep_univ := by
  intro n
  simp [sumRep_def]

end ErdosSwarm.Erdos1193
