import ErdosSwarm.Erdos944
import ErdosSwarm.Erdos944Cut
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Edge connectivity of graphs witnessing Erdős #944

If an edge deletion separates two vertices, every edge crossing the reachability class of
the first vertex was deleted. The cut bound therefore gives edge connectivity at least
`m * (r + 1)` for an `IsErdos944 (m + 1) r` graph. The circulant `G17` attains this bound.
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u

/-- Deleting fewer than `m * (r + 1)` edges preserves reachability between every two vertices. -/
theorem isEdgeConnected_of_isErdos944 {V : Type u} (G : SimpleGraph V) {m r : ℕ}
    (hm : 1 ≤ m) (h : G.IsErdos944 (m + 1) r) : G.IsEdgeConnected (m * (r + 1)) := by
  intro u v F hF
  by_contra hv
  let S : Set V := {x | (G.deleteEdges F).Reachable u x}
  have hsub : cutEdges G S ⊆ F := by
    rintro _ ⟨hxy, x, hx, y, hy, rfl⟩
    by_contra hkeep
    have hadj : (G.deleteEdges F).Adj x y := deleteEdges_adj.mpr ⟨hxy, hkeep⟩
    exact hy (Reachable.trans hx hadj.reachable)
  have hcut := mul_succ_le_ncard_cutEdges G hm h (S := S) ⟨u, Reachable.rfl⟩ ⟨v, hv⟩
  exact hF.not_ge <| (Nat.cast_le.mpr hcut).trans <|
    (Set.ncard_le_encard _).trans (Set.encard_le_encard hsub)

/-- The 17-vertex circulant has edge connectivity exactly eight. -/
theorem G17_edgeConnectivity : G17.{0}.IsEdgeConnected 8 ∧ ¬ G17.{0}.IsEdgeConnected 9 := by
  refine ⟨isEdgeConnected_of_isErdos944 G17 (m := 4) (r := 1) (by decide)
    ⟨G17_isCritical, G17_one_lt_ncard⟩, ?_⟩
  intro h
  let : DecidableRel G17.{0}.Adj := fun _ _ => decidable_of_iff _ G17_adj.symm
  have hdeg : G17.degree (ULift.up 0) = 8 := by decide +kernel
  have hle := h.le_degree (u := ULift.up 0)
  omega

end ErdosSwarm.Erdos944
