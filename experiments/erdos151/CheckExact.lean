import ErdosSwarm

/-!
# Check: Erdős #151, the exact maximum of `τ` over triangle-free graphs

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos151/CheckExact.lean`

Restates the three statements of `ErdosSwarm.Erdos151Exact`, evaluates the empty, edgeless and
one-edge cases, and pins the axioms.
-/

open SimpleGraph

-- (1) `τ(G) = |V| - α(G)` for every finite triangle-free graph.
example {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    cliqueTransversalNumber G = Fintype.card V - G.indepNum :=
  ErdosSwarm.Erdos151Exact.cliqueTransversalNumber_eq_card_sub_indepNum hG

-- (2) `n - H(n)` is the greatest `τ` over triangle-free graphs on `Fin n`, and the witness.
example (n : ℕ) :
    IsGreatest {q : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      cliqueTransversalNumber G = q} (n - Erdos151.H n) :=
  ErdosSwarm.Erdos151Exact.isGreatest_cliqueTransversalNumber n

example (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.indepNum = Erdos151.H n :=
  ErdosSwarm.Erdos151Exact.exists_cliqueFree_three_indepNum_eq_H n

-- (3) The FC main proposition, by `type_of%` and written out token for token as in FC 151.lean,
-- is equivalent to: every graph on `Fin n` is matched in `τ` by a triangle-free graph.
example : type_of% @_root_.Erdos151.erdos_151 ↔
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ G' : SimpleGraph (Fin n),
      G'.CliqueFree 3 ∧ cliqueTransversalNumber G ≤ cliqueTransversalNumber G' :=
  ErdosSwarm.Erdos151Exact.erdos_151_iff

section Literal

namespace Erdos151

example : (∀ (n : ℕ) (G : SimpleGraph (Fin n)), cliqueTransversalNumber G ≤ n - H n) ↔
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ G' : SimpleGraph (Fin n),
      G'.CliqueFree 3 ∧ cliqueTransversalNumber G ≤ cliqueTransversalNumber G' :=
  ErdosSwarm.Erdos151Exact.erdos_151_iff

end Erdos151

end Literal

section Cases

-- The empty vertex set: `τ = 0`, `H(0) = 0`, and the greatest `τ` on `Fin 0` is `0`.
example (G : SimpleGraph (Fin 0)) : cliqueTransversalNumber G = 0 := by
  rw [ErdosSwarm.Erdos151Exact.cliqueTransversalNumber_eq_card_sub_indepNum
    (cliqueFree_of_card_lt (by simp))]
  simp

example : Erdos151.H 0 = 0 := by
  obtain ⟨G, -, hG⟩ := ErdosSwarm.Erdos151Exact.exists_cliqueFree_three_indepNum_eq_H 0
  rw [← hG]
  simp

example : IsGreatest {q : ℕ | ∃ G : SimpleGraph (Fin 0), G.CliqueFree 3 ∧
    cliqueTransversalNumber G = q} 0 := by
  simpa using ErdosSwarm.Erdos151Exact.isGreatest_cliqueTransversalNumber 0

-- The edgeless graph: `α = |V|`, so `τ = 0`.
example : cliqueTransversalNumber (⊥ : SimpleGraph (Fin 3)) = 0 := by
  have h3 : (Finset.univ : Finset (Fin 3)).card ≤ (⊥ : SimpleGraph (Fin 3)).indepNum :=
    IsIndepSet.card_le_indepNum fun _ _ _ _ _ h => h
  rw [ErdosSwarm.Erdos151Exact.cliqueTransversalNumber_eq_card_sub_indepNum
    (cliqueFree_bot (by norm_num))]
  simp only [Finset.card_univ, Fintype.card_fin] at h3 ⊢
  omega

/-- One edge: in `⊤` on `Fin 2` any two distinct vertices are adjacent, so `α = 1`. -/
theorem indepNum_top_fin_two : (⊤ : SimpleGraph (Fin 2)).indepNum = 1 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (⊤ : SimpleGraph (Fin 2)).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    by_contra hab
    exact hs.isIndepSet ha hb hab hab
  · exact indepNum_pos

theorem top_fin_two_cliqueFree : (⊤ : SimpleGraph (Fin 2)).CliqueFree 3 :=
  cliqueFree_of_card_lt (by simp)

-- One edge on two vertices: `τ = 2 - 1 = 1`.
example : cliqueTransversalNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
  rw [ErdosSwarm.Erdos151Exact.cliqueTransversalNumber_eq_card_sub_indepNum
    top_fin_two_cliqueFree, indepNum_top_fin_two, Fintype.card_fin]

-- `H(2) = 1`: the single edge has `α = 1`, and every nonempty graph has `α ≥ 1`.
theorem H_two : Erdos151.H 2 = 1 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := ErdosSwarm.Erdos151.exists_isNIndepSet_H 2 ⊤ top_fin_two_cliqueFree
    rw [← indepNum_top_fin_two, ← hs.card_eq]
    exact hs.isIndepSet.card_le_indepNum
  · obtain ⟨G, -, hG⟩ := ErdosSwarm.Erdos151Exact.exists_cliqueFree_three_indepNum_eq_H 2
    rw [← hG]
    exact indepNum_pos

-- So the greatest `τ` of a triangle-free graph on `Fin 2` is `1`, attained by the single edge.
example : IsGreatest {q : ℕ | ∃ G : SimpleGraph (Fin 2), G.CliqueFree 3 ∧
    cliqueTransversalNumber G = q} 1 := by
  simpa [H_two] using ErdosSwarm.Erdos151Exact.isGreatest_cliqueTransversalNumber 2

end Cases

/--
info: 'ErdosSwarm.Erdos151Exact.cliqueTransversalNumber_eq_card_sub_indepNum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos151Exact.cliqueTransversalNumber_eq_card_sub_indepNum

/--
info: 'ErdosSwarm.Erdos151Exact.exists_cliqueFree_three_indepNum_eq_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos151Exact.exists_cliqueFree_three_indepNum_eq_H

/--
info: 'ErdosSwarm.Erdos151Exact.isGreatest_cliqueTransversalNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos151Exact.isGreatest_cliqueTransversalNumber

/--
info: 'ErdosSwarm.Erdos151Exact.erdos_151_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos151Exact.erdos_151_iff

/--
info: 'ErdosSwarm.Erdos151Exact.isBigMaximalClique_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos151Exact.isBigMaximalClique_pair

/--
info: 'ErdosSwarm.Erdos151Exact.isIndepSet_compl_of_isCliqueTransversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos151Exact.isIndepSet_compl_of_isCliqueTransversal
