import ErdosSwarm

/-! Root-import checks for the one-vertex gluing lemma and its criticality corollary. -/

open Erdos944 SimpleGraph ErdosSwarm.Erdos944.LargeK

universe u

example {V : Type u} [Finite V] {G : SimpleGraph V} {A B : Set V} {j : V}
    {q m₁ m₂ r : ℕ} (hr : r + 2 ≤ q)
    (hAB : A ∪ B = Set.univ) (hj : A ∩ B = {j})
    (hcross : ∀ a ∈ A, ∀ b ∈ B, a ≠ j → b ≠ j → G.Adj a b)
    (hA : Hyp944 (G.induce A) q m₁ r) (hB : Hyp944 (G.induce B) q m₂ r) :
    Hyp944 G q (m₁ + m₂) r :=
  hyp944_glue hr hAB hj hcross hA hB

-- The two punctured palettes can have different sizes.
example {V : Type u} [Finite V] {G : SimpleGraph V} {A B : Set V} {j : V}
    (hAB : A ∪ B = Set.univ) (hj : A ∩ B = {j})
    (hcross : ∀ a ∈ A, ∀ b ∈ B, a ≠ j → b ≠ j → G.Adj a b)
    (hA : Hyp944 (G.induce A) 4 4 1) (hB : Hyp944 (G.induce B) 4 6 1) :
    G.IsErdos944 11 1 :=
  isErdos944_of_hyp944 (hyp944_glue (by decide) hAB hj hcross hA hB)

#print axioms ErdosSwarm.Erdos944.LargeK.hyp944_glue
