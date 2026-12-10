import FormalConjectures.ErdosProblems.«554»

/-!
# The one-colour Ramsey number of the five-cycle

On five vertices every cycle edge has the unique colour. Conversely, a copy
of the five-cycle in any colour class uses five distinct vertices.
-/

namespace ErdosSwarm.Erdos554CycleFive

open SimpleGraph

theorem multicolourGraphRamsey_one_cycleGraph_five :
    multicolourGraphRamsey 1 (cycleGraph 5) = 5 := by
  unfold multicolourGraphRamsey
  apply IsLeast.csInf_eq
  constructor
  · intro C
    refine ⟨0, IsContained.of_le ?_⟩
    intro x y hxy
    exact (TopEdgeLabeling.labelGraph_adj x y).2 ⟨hxy.ne, Subsingleton.elim _ _⟩
  · intro n hn
    obtain ⟨_, ⟨copy⟩⟩ := hn (fun _ => 0)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding copy.toEmbedding

end ErdosSwarm.Erdos554CycleFive
