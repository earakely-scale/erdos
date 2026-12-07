import ErdosSwarm.Erdos944Degree
import ErdosSwarm.Erdos944Finite

/-!
# The edge set of a graph witnessing Erdős #944

Deleting every edge leaves a graph that can be coloured with one colour. When `k ≥ 2`,
the whole edge set is therefore critical. Its positive `ncard` implies that it is finite.

`natCard_mul_le_two_mul_ncard_edgeSet_of_isErdos944` is the handshaking form of the accepted
degree bound: if `G.IsErdos944 (m + 1) r`, then `Nat.card V * (m * (r + 1)) ≤ 2 * G.edgeSet.ncard`.
For `m = 0` the left side is `0`. Otherwise `finite_of_isErdos944` makes `V` finite, and summing
`mul_succ_le_degree_of_isErdos944` over all vertices with Mathlib's
`SimpleGraph.sum_degrees_eq_twice_card_edges` gives the bound. With the accepted 18-vertex bound
for `k = 4`, `r = 2`, every such witness has at least 81 edges
(`experiments/erdos944/edge-count/CheckEdgeCount.lean`). Lean-checked.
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

/-- Handshaking form of the degree bound: an `IsErdos944 (m + 1) r` graph satisfies
`Nat.card V * (m * (r + 1)) ≤ 2 * G.edgeSet.ncard`. No finiteness hypothesis is needed: for
`m ≥ 1` the vertex type is finite by `finite_of_isErdos944`. Lean-checked. -/
theorem natCard_mul_le_two_mul_ncard_edgeSet_of_isErdos944 {V : Type u} (G : SimpleGraph V)
    {m r : ℕ} (h : G.IsErdos944 (m + 1) r) :
    Nat.card V * (m * (r + 1)) ≤ 2 * G.edgeSet.ncard := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have : Finite V := finite_of_isErdos944 h (by omega)
  have := Fintype.ofFinite V
  calc Nat.card V * (m * (r + 1)) = ∑ _v : V, m * (r + 1) := by
        simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ v, G.degree v :=
        Finset.sum_le_sum fun v _ => mul_succ_le_degree_of_isErdos944 G h v
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    _ = 2 * G.edgeSet.ncard := by rw [← coe_edgeFinset, Set.ncard_coe_finset]

end ErdosSwarm.Erdos944
