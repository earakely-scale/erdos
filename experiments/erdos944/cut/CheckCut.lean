import ErdosSwarm

/-! Root-import checks for the nontrivial cut bound in Erdős problem 944. -/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u

example {V : Type u} (G : SimpleGraph V) (S : Set V) :
    cutEdges G S = {e | e ∈ G.edgeSet ∧ ∃ x ∈ S, ∃ y ∉ S, e = s(x, y)} := rfl

example {V : Type u} (G : SimpleGraph V) {m r : ℕ} (hm : 1 ≤ m)
    (h : G.IsErdos944 (m + 1) r) {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    m * (r + 1) ≤ (cutEdges G S).ncard :=
  mul_succ_le_ncard_cutEdges G hm h hS hSc

example {V : Type u} (G : SimpleGraph V) (h : G.IsErdos944 4 2)
    {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : 9 ≤ (cutEdges G S).ncard :=
  mul_succ_le_ncard_cutEdges G (m := 3) (by decide) h hS hSc

-- The cut around v recovers the degree bound for nontrivial finite graphs.
example {V : Type u} [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m r : ℕ} (h : G.IsErdos944 (m + 1) r) (v : V) : m * (r + 1) ≤ G.degree v := by
  classical
  obtain _ | m := m
  · simp
  obtain ⟨w, hw⟩ := exists_ne v
  have bound := mul_succ_le_ncard_cutEdges G (Nat.succ_pos m) h
    (Set.singleton_nonempty v) ⟨w, hw⟩
  rwa [cutEdges_singleton, ← Set.fintypeCard_eq_ncard, G.card_incidenceSet_eq_degree] at bound

#print axioms mul_succ_le_ncard_cutEdges
#print axioms cutEdges_singleton

end ErdosSwarm.Erdos944
