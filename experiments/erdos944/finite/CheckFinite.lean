import ErdosSwarm

/-! Root-import checks for the finite vertex reduction and its application to the order bound. -/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944.FiniteCheck

universe u

example {V : Type u} {G : SimpleGraph V} {k r : ℕ} (h : G.IsErdos944 k r) (hk : 2 ≤ k) :
    Finite V := finite_of_isErdos944 h hk

example {k r : ℕ} (hk : 2 ≤ k) :
    (∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r) ↔
      ∃ n, ∃ G : SimpleGraph (Fin n), G.IsErdos944 k r :=
  exists_isErdos944_iff_fin.{u} hk

example {k r : ℕ} (hk : 2 ≤ k) :
    (∃ (V : Type 2) (G : SimpleGraph V), _root_.Erdos944.SimpleGraph.IsErdos944 G k r) ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)), _root_.Erdos944.SimpleGraph.IsErdos944 G k r :=
  exists_isErdos944_iff_fin.{2} hk

example (G : SimpleGraph ℕ) {k r : ℕ} (hk : 2 ≤ k) : ¬ G.IsErdos944 k r :=
  fun h => Infinite.not_finite (finite_of_isErdos944 h hk)

example : ∀ (V : Type 2) (G : SimpleGraph V), G.IsErdos944 4 2 → 18 ≤ Nat.card V := by
  intro V G h
  have := finite_of_isErdos944 h (by decide)
  exact eighteen_le_natCard_of_isErdos944_four_two G h

example : (type_of% @_root_.Erdos944.erdos_944.{u}) ↔
    ∀ k ≥ 4, ∀ r ≥ 1, ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsErdos944 k r := by
  constructor
  · intro h k hk r hr
    exact (exists_isErdos944_iff_fin.{u} (by omega)).mp (h k hk r hr)
  · intro h k hk r hr
    exact (exists_isErdos944_iff_fin.{u} (by omega)).mpr (h k hk r hr)

end ErdosSwarm.Erdos944.FiniteCheck

#print axioms ErdosSwarm.Erdos944.finite_of_isErdos944
#print axioms ErdosSwarm.Erdos944.exists_isErdos944_iff_fin
