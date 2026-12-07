import ErdosSwarm

/-! # The cutoff of 15, exact vertex counts and the eventual statement for Erdős #944 -/

open Erdos944 SimpleGraph ErdosSwarm.Erdos944.LargeK

universe u

namespace CheckSmallK

theorem isErdos944_strip (r : ℕ) (hr : 1 ≤ r) (k : ℕ)
    (hk : 15 ≤ k ∨ k ∈ ({7, 9, 10, 11, 13} : Finset ℕ)) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 k r :=
  ErdosSwarm.Erdos944.LargeK.isErdos944_strip r hr k hk

theorem isErdos944_uniform_fifteen (r : ℕ) (hr : 1 ≤ r) (k : ℕ)
    (hk : 15 ≤ k ∨ k ∈ ({7, 9, 10, 11, 13} : Finset ℕ)) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V),
      Nat.card V = (k - 1) * (r + 1) ^ 2 + 1 ∧ G.IsErdos944 k r :=
  ErdosSwarm.Erdos944.LargeK.isErdos944_uniform_fifteen r hr k hk

example : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 7 1 :=
  isErdos944_strip 1 (by decide) 7 (by decide)

example : ∃ (V : Type 3) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 15 50 :=
  isErdos944_strip 50 (by decide) 15 (by decide)

example : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 11 2 :=
  isErdos944_strip 2 (by decide) 11 (by decide)

example : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    Nat.card V = 82 ∧ G.IsErdos944 10 2 :=
  isErdos944_uniform_fifteen 2 (by decide) 10 (by decide)

example : ∃ (V : Type 1) (_ : Finite V) (G : SimpleGraph V),
    Nat.card V = 154 ∧ G.IsErdos944 18 2 :=
  isErdos944_uniform_fifteen 2 (by decide) 18 (by decide)

example : type_of% @Erdos944.erdos_944.variants.large_k_for_any_r.{u} := by
  intro r hr
  rw [Filter.eventually_atTop]
  refine ⟨15, fun k hk => ?_⟩
  obtain ⟨V, _, G, hG⟩ := isErdos944_strip.{u} r hr k (Or.inl hk)
  exact ⟨V, G, hG⟩

end CheckSmallK

#print axioms ErdosSwarm.Erdos944.LargeK.isErdos944_strip
#print axioms ErdosSwarm.Erdos944.LargeK.isErdos944_uniform_fifteen
