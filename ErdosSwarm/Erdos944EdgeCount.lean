import FormalConjectures.ErdosProblems.«944»

/-!
# The edge set of a graph witnessing Erdős #944

Deleting every edge leaves a graph that can be coloured with one colour. When `k ≥ 2`,
the whole edge set is therefore critical. Its positive `ncard` implies that it is finite.
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u

/-- A witness of chromatic number at least two has more than `r` edges. -/
theorem lt_ncard_edgeSet_of_isErdos944 {V : Type u} {G : SimpleGraph V} {k r : ℕ}
    (h : G.IsErdos944 k r) (hk : 2 ≤ k) : r < G.edgeSet.ncard := by
  apply h.2 G.edgeSet
  rw [IsCriticalEdges, h.1.1]
  have hc : (G.deleteEdges G.edgeSet).Colorable 1 := colorable_one_iff.mpr (by simp)
  exact hc.chromaticNumber_le.trans_lt (by exact_mod_cast (show 1 < k from hk))

/-- A witness of chromatic number at least two has finitely many edges. -/
theorem edgeSet_finite_of_isErdos944 {V : Type u} {G : SimpleGraph V} {k r : ℕ}
    (h : G.IsErdos944 k r) (hk : 2 ≤ k) : G.edgeSet.Finite :=
  Set.finite_of_ncard_pos (Nat.zero_lt_of_lt (lt_ncard_edgeSet_of_isErdos944 h hk))

end ErdosSwarm.Erdos944
