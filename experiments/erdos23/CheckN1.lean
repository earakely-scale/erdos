import ErdosSwarm

/-!
# The five-vertex bound for Erdős #23

Both exports prove the literal Formal Conjectures statement under its classical scope.
-/

open SimpleGraph BigOperators

namespace Erdos23

open scoped Classical in
example :
    ∀ (G : SimpleGraph (Fin 5)), G.CliqueFree 3 → ∃ (H : SimpleGraph (Fin 5)),
        H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 1 :=
  ErdosSwarm.Erdos23.n1

open scoped Classical in
example :
    ∀ (G : SimpleGraph (Fin 5)), G.CliqueFree 3 → ∃ (H : SimpleGraph (Fin 5)),
        H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 1 :=
  ErdosSwarm.Results.erdos_23_variants_n1

end Erdos23

/-- info: 'ErdosSwarm.Erdos23.n1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos23.n1

/-- info: 'ErdosSwarm.Results.erdos_23_variants_n1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_23_variants_n1
