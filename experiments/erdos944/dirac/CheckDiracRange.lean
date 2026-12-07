import ErdosSwarm

/-! Check the two chromatic cutoffs against the Formal Conjectures predicate. -/

open ErdosSwarm.Erdos944

universe u

example {V : Type u} (G : SimpleGraph V) {k r : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 3) (hr : 1 ≤ r) :
    ¬ _root_.Erdos944.SimpleGraph.IsErdos944 G k r :=
  not_isErdos944_of_two_le_of_le_three G hk hk' hr

example {k : ℕ} (hk : 2 ≤ k) :
    (∃ (V : Type u) (G : SimpleGraph V), _root_.Erdos944.SimpleGraph.IsErdos944 G k 1) ↔
      4 ≤ k :=
  exists_isErdos944_one_iff_four_le.{u} hk

example {V : Type 2} (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    ¬ _root_.Erdos944.SimpleGraph.IsErdos944 G 2 r :=
  not_isErdos944_of_two_le_of_le_three G le_rfl (by decide) hr

example : ¬ ∃ (V : Type 2) (G : SimpleGraph V), _root_.Erdos944.SimpleGraph.IsErdos944 G 3 1 :=
  fun h => (by decide : ¬ 4 ≤ 3) ((exists_isErdos944_one_iff_four_le.{2} (by decide)).mp h)

example : ∃ (V : Type 2) (G : SimpleGraph V), _root_.Erdos944.SimpleGraph.IsErdos944 G 4 1 :=
  (exists_isErdos944_one_iff_four_le.{2} (by decide)).mpr le_rfl

#print axioms ErdosSwarm.Erdos944.not_isErdos944_of_two_le_of_le_three
#print axioms ErdosSwarm.Erdos944.exists_isErdos944_one_iff_four_le
