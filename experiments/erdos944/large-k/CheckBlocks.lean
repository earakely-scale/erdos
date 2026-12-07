import ErdosSwarm

/-!
# Root-import checks for square block sums in Erdős #944

The examples exercise the base cases and induction, an exceptional chromatic
number below the cutoff, and the cutoff itself at universe two.
-/

open Erdos944 SimpleGraph ErdosSwarm.Erdos944.LargeK

universe u

example {q r : ℕ} (hr : r + 2 ≤ q)
    (hb : ∀ a ∈ ({3, 4, 5} : Finset ℕ), ∀ b ∈ ({3, 4, 5} : Finset ℕ), Realizable q (a * b) r) :
    ∀ m : ℕ, (27 ≤ m ∨ m ∈ ({9, 12, 15, 16, 18, 20, 21, 24, 25} : Finset ℕ)) →
      Realizable q m r :=
  realizable_of_blocks hr hb

example
    (hsq : ∀ r : ℕ, 1 ≤ r → ∀ a ∈ ({3, 4, 5} : Finset ℕ), ∀ b ∈ ({3, 4, 5} : Finset ℕ),
      Realizable ((r + 1) ^ 2) (a * b) r)
    (r : ℕ) (hr : 1 ≤ r) (k : ℕ)
    (hk : 28 ≤ k ∨ k ∈ ({10, 13, 16, 17, 19, 21, 22, 25, 26} : Finset ℕ)) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 k r :=
  isErdos944_of_square_blocks hsq r hr k hk

example {q r : ℕ} (hr : r + 2 ≤ q)
    (hb : ∀ a ∈ ({3, 4, 5} : Finset ℕ), ∀ b ∈ ({3, 4, 5} : Finset ℕ), Realizable q (a * b) r) :
    Realizable q 33 r ∧ Realizable q 100 r :=
  ⟨realizable_of_blocks hr hb 33 (by decide), realizable_of_blocks hr hb 100 (by decide)⟩

example
    (hsq : ∀ r : ℕ, 1 ≤ r → ∀ a ∈ ({3, 4, 5} : Finset ℕ), ∀ b ∈ ({3, 4, 5} : Finset ℕ),
      Realizable ((r + 1) ^ 2) (a * b) r) :
    (∃ (V : Type 2) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 19 8) ∧
      ∃ (V : Type 2) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 28 8 :=
  ⟨isErdos944_of_square_blocks hsq 8 (by decide) 19 (by decide),
    isErdos944_of_square_blocks hsq 8 (by decide) 28 (by decide)⟩

#print axioms ErdosSwarm.Erdos944.LargeK.realizable_of_blocks
#print axioms ErdosSwarm.Erdos944.LargeK.isErdos944_of_square_blocks
