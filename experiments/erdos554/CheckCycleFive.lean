import ErdosSwarm

/-!
# Checks for the one-colour five-cycle in Erdős #554
-/

namespace Erdos554

open Filter SimpleGraph

example :
    multicolourGraphRamsey 1 (cycleGraph 5) = 5 :=
  ErdosSwarm.Erdos554CycleFive.multicolourGraphRamsey_one_cycleGraph_five

example : type_of% @_root_.Erdos554.multicolourGraphRamsey_one_cycleGraph_five :=
  ErdosSwarm.Results.erdos_554_multicolourGraphRamsey_one_cycleGraph_five

example : ∃ C : TopEdgeLabeling (Fin 4) (Fin 1), ¬ (cycleGraph 5).IsContained (C.labelGraph 0) := by
  refine ⟨fun _ => 0, ?_⟩
  rintro ⟨copy⟩
  simpa using Fintype.card_le_of_embedding copy.toEmbedding

/-- info: 'ErdosSwarm.Results.erdos_554_multicolourGraphRamsey_one_cycleGraph_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_554_multicolourGraphRamsey_one_cycleGraph_five

end Erdos554
