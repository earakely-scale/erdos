import ErdosSwarm.Erdos151

/-!
# Erdős Problem 151: the exact maximum of `τ` over triangle-free graphs

`τ(G)` (`cliqueTransversalNumber`) is the least size of a vertex set meeting every maximal clique
of `G` with at least two vertices. The accepted `ErdosSwarm.Erdos151.cliqueFree_three` gives
`τ(G) ≤ n - H(n)` for triangle-free `G` on `Fin n`. Here we show that this bound is attained.

* `cliqueTransversalNumber_eq_card_sub_indepNum`: for every finite triangle-free graph,
  `τ(G) = |V| - α(G)`. In a triangle-free graph every edge `{u, v}` is a maximal clique with two
  vertices, and every clique has at most two vertices. So clique transversals are exactly the
  vertex covers, and complements of vertex covers are exactly the independent sets.
* `exists_cliqueFree_three_indepNum_eq_H`: some triangle-free graph on `Fin n` has `α(G) = H(n)`.
  This comes straight from the definition of `H(n)` as a supremum: `H(n) + 1` is not in the set,
  so some triangle-free graph has no independent set with `H(n) + 1` vertices.
* `isGreatest_cliqueTransversalNumber`: `n - H(n)` is the greatest value of `τ` over
  triangle-free graphs on `Fin n`.
* `erdos_151_iff`: the FC main proposition `erdos_151` holds if and only if, for each graph `G`
  on `Fin n`, some triangle-free graph on `Fin n` has at least as large a `τ`. This is a
  reformulation, not a proof of the open question.
-/

open SimpleGraph Finset

namespace ErdosSwarm.Erdos151Exact

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
/-- In a triangle-free graph, an edge `{u, v}` is a maximal clique with two vertices. -/
theorem isBigMaximalClique_pair [DecidableEq V] (hG : G.CliqueFree 3) {u v : V}
    (huv : G.Adj u v) : G.IsBigMaximalClique {u, v} := by
  refine ⟨⟨?_, fun t ht hsub => ?_⟩, ?_⟩
  · show G.IsClique (({u, v} : Finset V) : Set V)
    rw [coe_pair]
    exact isClique_pair.mpr fun _ => huv
  · intro x hx
    by_contra hxuv
    simp only [mem_insert, mem_singleton, not_or] at hxuv
    have hu : u ∈ t := hsub (mem_insert_self u {v})
    have hv : v ∈ t := hsub (mem_insert_of_mem (mem_singleton_self v))
    refine hG {u, v, x} (is3Clique_triple_iff.mpr ⟨huv, ?_, ?_⟩)
    · exact ht hu hx (Ne.symm hxuv.1)
    · exact ht hv hx (Ne.symm hxuv.2)
  · rw [card_pair huv.ne]

/-- In a triangle-free graph, the complement of a clique transversal is independent. -/
theorem isIndepSet_compl_of_isCliqueTransversal [DecidableEq V] (hG : G.CliqueFree 3)
    {T : Finset V} (hT : G.IsCliqueTransversal T) : G.IsIndepSet (Tᶜ : Finset V) := by
  intro u hu v hv huv hadj
  obtain ⟨w, hw, hwT⟩ := hT _ (isBigMaximalClique_pair hG hadj)
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact (mem_compl.mp (mem_coe.mp hu)) hwT
  · exact (mem_compl.mp (mem_coe.mp hv)) hwT

/-- For every finite triangle-free graph, `τ(G) = |V| - α(G)`. -/
theorem cliqueTransversalNumber_eq_card_sub_indepNum (hG : G.CliqueFree 3) :
    cliqueTransversalNumber G = Fintype.card V - G.indepNum := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have h := ErdosSwarm.Erdos151.cliqueTransversalNumber_le_of_avoid (G := G) s
      fun t ht => ErdosSwarm.Erdos151.not_subset_of_isIndepSet hs.isIndepSet ht
    rwa [hs.card_eq] at h
  · have hne : {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}.Nonempty :=
      ⟨_, univ, fun s hs => by
        obtain ⟨v, hv⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) hs.2)
        exact ⟨v, hv, mem_univ v⟩, rfl⟩
    obtain ⟨T, hT, hcard⟩ := Nat.sInf_mem hne
    have hind : (Tᶜ).card ≤ G.indepNum :=
      IsIndepSet.card_le_indepNum (isIndepSet_compl_of_isCliqueTransversal hG hT)
    rw [card_compl] at hind
    change Fintype.card V - G.indepNum ≤ sInf _
    rw [← hcard]
    omega

/-- Some triangle-free graph on `Fin n` has independence number exactly `H(n)`. -/
theorem exists_cliqueFree_three_indepNum_eq_H (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.indepNum = Erdos151.H n := by
  classical
  set S := {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} with hSdef
  have hbdd : BddAbove S := by
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨s, hs⟩ := hk ⊥ (cliqueFree_bot (by norm_num))
    rw [← hs.card_eq]
    simpa using s.card_le_univ
  have hnot : Erdos151.H n + 1 ∉ S := fun h =>
    Nat.not_succ_le_self _ (le_csSup hbdd h)
  simp only [hSdef, Set.mem_ofPred_eq, not_forall, not_exists] at hnot
  obtain ⟨G, hG, hno⟩ := hnot
  refine ⟨G, hG, le_antisymm ?_ ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (show Erdos151.H n + 1 ≤ s.card by
      rw [hs.card_eq]; omega)
    exact hno t ⟨hs.isIndepSet.mono (by exact_mod_cast hts), htc⟩
  · obtain ⟨s, hs⟩ := ErdosSwarm.Erdos151.exists_isNIndepSet_H n G hG
    exact hs.card_eq ▸ hs.isIndepSet.card_le_indepNum

/-- `n - H(n)` is the greatest clique transversal number of a triangle-free graph on `Fin n`. -/
theorem isGreatest_cliqueTransversalNumber (n : ℕ) :
    IsGreatest {q : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      cliqueTransversalNumber G = q} (n - Erdos151.H n) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG, hα⟩ := exists_cliqueFree_three_indepNum_eq_H n
    exact ⟨G, hG, by rw [cliqueTransversalNumber_eq_card_sub_indepNum hG, hα, Fintype.card_fin]⟩
  · rintro q ⟨G, hG, rfl⟩
    exact ErdosSwarm.Erdos151.cliqueFree_three n G hG

/-- The FC main proposition `erdos_151` holds if and only if every graph on `Fin n` has a
triangle-free graph on `Fin n` with at least as large a clique transversal number. -/
theorem erdos_151_iff : type_of% @_root_.Erdos151.erdos_151 ↔
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ G' : SimpleGraph (Fin n),
      G'.CliqueFree 3 ∧ cliqueTransversalNumber G ≤ cliqueTransversalNumber G' := by
  constructor
  · intro h n G
    obtain ⟨⟨G', hG', hτ⟩, -⟩ := isGreatest_cliqueTransversalNumber n
    exact ⟨G', hG', hτ ▸ h n G⟩
  · intro h n G
    obtain ⟨G', hG', hle⟩ := h n G
    exact hle.trans (ErdosSwarm.Erdos151.cliqueFree_three n G' hG')

end ErdosSwarm.Erdos151Exact
