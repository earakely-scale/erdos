import ErdosSwarm

/-! Root-import checks for isomorphism invariance and the five-chromatic witness in `Type 2`. -/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944.IsoCheck

universe u v

example {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    {k r : ℕ} (e : G ≃g H) (h : G.IsErdos944 k r) : H.IsErdos944 k r :=
  isErdos944_of_iso e h

example {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    {k r : ℕ} (e : G ≃g H) : G.IsErdos944 k r ↔ H.IsErdos944 k r :=
  isErdos944_iff_of_iso e

example {k r : ℕ} (h : ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r) :
    ∃ (V : Type (max u v)) (G : SimpleGraph V), G.IsErdos944 k r :=
  exists_isErdos944_ulift.{u, v} h

example : ∃ (V : Type 2) (G : SimpleGraph V), G.IsErdos944 5 2 := by
  apply exists_isErdos944_ulift.{0, 2}
  exact ⟨_, _, LargeK.isErdos944_of_hyp944 LargeK.squareGraph_three_two_two_hyp944⟩

end ErdosSwarm.Erdos944.IsoCheck

#print axioms ErdosSwarm.Erdos944.isErdos944_of_iso
#print axioms ErdosSwarm.Erdos944.isErdos944_iff_of_iso
#print axioms ErdosSwarm.Erdos944.exists_isErdos944_ulift
