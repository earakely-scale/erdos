import ErdosSwarm

/-! Checks for the ordered sum count in Erdős problem 1193. -/

open AdditiveCombinatorics Set

namespace Erdos1193

example (n : ℕ) : sumRep (Set.univ : Set ℕ) n = n + 1 :=
  ErdosSwarm.Results.erdos_1193_variants_sumRep_univ n

example : sumRep Set.univ 0 = 1 :=
  ErdosSwarm.Results.erdos_1193_variants_sumRep_univ 0

example : sumRep Set.univ 4 = 5 :=
  ErdosSwarm.Results.erdos_1193_variants_sumRep_univ 4

end Erdos1193

/--
info: 'ErdosSwarm.Results.erdos_1193_variants_sumRep_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1193_variants_sumRep_univ
