import ErdosSwarm

/-! Root-import checks for the edge-count bound and its application to the 37-vertex witness,
and for the handshaking bound `Nat.card V * (m * (r + 1)) ≤ 2 * G.edgeSet.ncard`, which with the
accepted 18-vertex bound gives at least 81 edges for every `IsErdos944 4 2` witness. -/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944.EdgeCountCheck

universe u

theorem lt_ncard_edgeSet_of_isErdos944 {V : Type u} {G : SimpleGraph V} {k r : ℕ}
    (h : G.IsErdos944 k r) (hk : 2 ≤ k) : r < G.edgeSet.ncard :=
  ErdosSwarm.Erdos944.lt_ncard_edgeSet_of_isErdos944 h hk

theorem edgeSet_finite_of_isErdos944 {V : Type u} {G : SimpleGraph V} {k r : ℕ}
    (h : G.IsErdos944 k r) (hk : 2 ≤ k) : G.edgeSet.Finite :=
  ErdosSwarm.Erdos944.edgeSet_finite_of_isErdos944 h hk

example : 2 < (LargeK.squareGraph 3 2 2).edgeSet.ncard :=
  lt_ncard_edgeSet_of_isErdos944
    (LargeK.isErdos944_of_hyp944 LargeK.squareGraph_three_two_two_hyp944) (by decide)

/-- The general handshaking inequality, with only `h` as a premise. -/
theorem natCard_mul_le_two_mul_ncard_edgeSet_of_isErdos944 {V : Type u} (G : SimpleGraph V)
    {m r : ℕ} (h : G.IsErdos944 (m + 1) r) :
    Nat.card V * (m * (r + 1)) ≤ 2 * G.edgeSet.ncard :=
  ErdosSwarm.Erdos944.natCard_mul_le_two_mul_ncard_edgeSet_of_isErdos944 G h

/-- Every `IsErdos944 4 2` witness has at least 81 edges: `18 * (3 * 3) = 162 ≤ 2 * E`. -/
theorem eighty_one_le_ncard_edgeSet_of_isErdos944_four_two {V : Type u} (G : SimpleGraph V)
    (h : G.IsErdos944 4 2) : 81 ≤ G.edgeSet.ncard := by
  have : Finite V := ErdosSwarm.Erdos944.finite_of_isErdos944 h (by norm_num)
  have hV := ErdosSwarm.Erdos944.eighteen_le_natCard_of_isErdos944_four_two G h
  have hE := natCard_mul_le_two_mul_ncard_edgeSet_of_isErdos944 (m := 3) (r := 2) G h
  omega

/-- The same bound in a higher universe. -/
example {V : Type 2} (G : SimpleGraph V) (h : G.IsErdos944 4 2) : 81 ≤ G.edgeSet.ncard :=
  eighty_one_le_ncard_edgeSet_of_isErdos944_four_two G h

/-- At `m = 0` the inequality is trivial and holds for any vertex type. -/
example {V : Type u} (G : SimpleGraph V) {r : ℕ} (h : G.IsErdos944 1 r) :
    Nat.card V * (0 * (r + 1)) ≤ 2 * G.edgeSet.ncard :=
  natCard_mul_le_two_mul_ncard_edgeSet_of_isErdos944 G h

end ErdosSwarm.Erdos944.EdgeCountCheck

#print axioms ErdosSwarm.Erdos944.lt_ncard_edgeSet_of_isErdos944
#print axioms ErdosSwarm.Erdos944.edgeSet_finite_of_isErdos944
#print axioms ErdosSwarm.Erdos944.natCard_mul_le_two_mul_ncard_edgeSet_of_isErdos944
#print axioms ErdosSwarm.Erdos944.EdgeCountCheck.eighty_one_le_ncard_edgeSet_of_isErdos944_four_two
