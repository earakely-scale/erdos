import ErdosSwarm.Erdos775MoonMoser

/-!
# Erdős Problem 775: basic facts about the set of maximal-clique sizes

FC's `SimpleGraph.cliqueSizes G` is the set of sizes of the maximal cliques of `G`. The accepted
`ErdosSwarm.Erdos775.moon_moser` bounds `#cliqueSizes G` from above by `n - log₂ n + 3`. Here are
the basic facts at the other end, for graphs on `Fin n`.

* `cliqueSizes_subset_Icc`: for `n ≥ 1` every maximal clique has between `1` and `n` vertices.
  It has at most `n` because it is a subset of `Fin n`. It is nonempty because `∅ ⊆ {v}` and a
  single vertex is a clique, so `∅` is not maximal.
* `cliqueSizes_nonempty`: `∅` is a clique and `Finset (Fin n)` is finite, so some maximal clique
  contains `∅`.
* `one_le_ncard_cliqueSizes_le`: hence `1 ≤ #cliqueSizes G ≤ n` for `n ≥ 1`.
* `cliqueSizes_top`: in the complete graph every set is a clique, so `univ` is the only maximal
  clique and `cliqueSizes ⊤ = {n}`.
-/

namespace ErdosSwarm.Erdos775CliqueSizesBasic

open Finset

/-- For `n ≥ 1`, every maximal clique of a graph on `Fin n` has between `1` and `n` vertices. -/
theorem cliqueSizes_subset_Icc {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    SimpleGraph.cliqueSizes G ⊆ Set.Icc 1 n := by
  rintro k ⟨S, hS, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
    rintro rfl
    have hv : G.IsClique (({⟨0, hn⟩} : Finset (Fin n)) : Set (Fin n)) := by simp
    have h := hS.2 hv (Finset.empty_subset _)
    simp at h
  · simpa using Finset.card_le_univ S

/-- Every graph on `Fin n` has a maximal clique, so `cliqueSizes G` is nonempty. -/
theorem cliqueSizes_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) :
    (SimpleGraph.cliqueSizes G).Nonempty := by
  have h0 : G.IsClique ((∅ : Finset (Fin n)) : Set (Fin n)) := by simp
  obtain ⟨S, -, hS⟩ :=
    (Set.toFinite {T : Finset (Fin n) | G.IsClique (T : Set (Fin n))}).exists_le_maximal h0
  exact ⟨S.card, S, hS, rfl⟩

/-- For `n ≥ 1`, a graph on `Fin n` has between `1` and `n` distinct maximal-clique sizes. -/
theorem one_le_ncard_cliqueSizes_le {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    1 ≤ (SimpleGraph.cliqueSizes G).ncard ∧ (SimpleGraph.cliqueSizes G).ncard ≤ n := by
  refine ⟨?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 ((Set.ncard_pos ((Set.finite_Icc 1 n).subset
      (cliqueSizes_subset_Icc hn G))).2 (cliqueSizes_nonempty G)).ne'
  · calc (SimpleGraph.cliqueSizes G).ncard ≤ (Set.Icc 1 n).ncard :=
          Set.ncard_le_ncard (cliqueSizes_subset_Icc hn G) (Set.finite_Icc 1 n)
      _ = n := by simp [Set.ncard_eq_toFinset_card']

/-- In the complete graph on `Fin n`, `univ` is the only maximal clique, so the only
maximal-clique size is `n`. -/
theorem cliqueSizes_top (n : ℕ) :
    SimpleGraph.cliqueSizes (⊤ : SimpleGraph (Fin n)) = {n} := by
  ext k
  simp only [SimpleGraph.cliqueSizes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hU : (⊤ : SimpleGraph (Fin n)).IsClique ((univ : Finset (Fin n)) : Set (Fin n)) :=
      SimpleGraph.IsClique.top _
    have h := hS.2 hU (Finset.subset_univ S)
    rw [Finset.univ_subset_iff.1 h, Finset.card_univ, Fintype.card_fin]
  · rintro rfl
    refine ⟨univ, ⟨SimpleGraph.IsClique.top _, fun T _ _ => Finset.subset_univ T⟩, ?_⟩
    rw [Finset.card_univ, Fintype.card_fin]

end ErdosSwarm.Erdos775CliqueSizesBasic
