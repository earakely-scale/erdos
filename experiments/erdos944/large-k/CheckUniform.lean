import ErdosSwarm

/-!
# Root-import checks for the uniform cutoff in Erdős #944
-/

open Erdos944 SimpleGraph ErdosSwarm.Erdos944.LargeK

universe u

namespace CheckUniform

theorem realizable_square {s a b : ℕ} (hs : 2 ≤ s) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Realizable (s ^ 2) (a * b) (s - 1) :=
  ErdosSwarm.Erdos944.LargeK.realizable_square hs ha hb

theorem isErdos944_uniform (r : ℕ) (hr : 1 ≤ r) (k : ℕ)
    (hk : 28 ≤ k ∨ k ∈ ({10, 13, 16, 17, 19, 21, 22, 25, 26} : Finset ℕ)) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 k r :=
  ErdosSwarm.Erdos944.LargeK.isErdos944_uniform r hr k hk

end CheckUniform

example : type_of% @Erdos944.erdos_944.variants.large_k_for_any_r.{u} := by
  intro r hr
  rw [Filter.eventually_atTop]
  refine ⟨28, fun k hk => ?_⟩
  obtain ⟨V, _, G, hG⟩ := isErdos944_uniform.{u} r hr k (Or.inl hk)
  exact ⟨V, G, hG⟩

example : ∃ (V : Type 3) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 10 50 :=
  isErdos944_uniform 50 (by decide) 10 (by decide)

#print axioms ErdosSwarm.Erdos944.LargeK.realizable_square
#print axioms ErdosSwarm.Erdos944.LargeK.isErdos944_uniform
