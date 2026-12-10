import ErdosSwarm

/-!
# Check: Erdős #151, `erdos_151.variants.cliqueFree_three` and `erdos_151.variants.sqrt_bound`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos151/CheckCliqueTransversal.lean`
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos151.erdos_151.variants.cliqueFree_three :=
  ErdosSwarm.Results.erdos_151_variants_cliqueFree_three

example : type_of% @_root_.Erdos151.erdos_151.variants.sqrt_bound :=
  ErdosSwarm.Results.erdos_151_variants_sqrt_bound

-- The same statements, written out token for token as in FC 151.lean.
section Literal

namespace Erdos151

open SimpleGraph

example (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) : cliqueTransversalNumber G ≤ n - H n :=
  ErdosSwarm.Results.erdos_151_variants_cliqueFree_three n G hG

example (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - Nat.sqrt n :=
  ErdosSwarm.Results.erdos_151_variants_sqrt_bound n G

end Erdos151

end Literal

section Cases

open SimpleGraph

-- `n = 2`: a single edge needs one vertex, and `2 - ⌊√2⌋ = 1`.
example (G : SimpleGraph (Fin 2)) : cliqueTransversalNumber G ≤ 1 := by
  simpa [(Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩ : (1 : ℕ) = Nat.sqrt 2).symm] using
    ErdosSwarm.Erdos151.sqrt_bound 2 G

-- `n = 9`: every graph on nine vertices has a clique transversal with at most six vertices.
example (G : SimpleGraph (Fin 9)) : cliqueTransversalNumber G ≤ 6 := by
  simpa [(Nat.eq_sqrt.2 ⟨by norm_num, by norm_num⟩ : (3 : ℕ) = Nat.sqrt 9).symm] using
    ErdosSwarm.Erdos151.sqrt_bound 9 G

-- The same bound for any finite vertex type.
example {V : Type} [Fintype V] (G : SimpleGraph V) :
    cliqueTransversalNumber G ≤ Fintype.card V - Nat.sqrt (Fintype.card V) :=
  ErdosSwarm.Erdos151.sqrt_bound_card G

-- A triangle-free graph on `Fin n` has an independent set with `H(n)` vertices.
example (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    ∃ s, G.IsNIndepSet (Erdos151.H n) s :=
  ErdosSwarm.Erdos151.exists_isNIndepSet_H n G hG

-- The general step: avoiding a set `S` that contains no big maximal clique.
example {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (hS : ∀ s, G.IsBigMaximalClique s → ¬ s ⊆ S) :
    cliqueTransversalNumber G ≤ Fintype.card V - S.card :=
  ErdosSwarm.Erdos151.cliqueTransversalNumber_le_of_avoid S hS

end Cases

/--
info: 'ErdosSwarm.Results.erdos_151_variants_cliqueFree_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_151_variants_cliqueFree_three

/--
info: 'ErdosSwarm.Results.erdos_151_variants_sqrt_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_151_variants_sqrt_bound
