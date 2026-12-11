import FormalConjectures.ErdosProblems.«619»

/-!
# Erdős #619 `variants.add_edges_diam_three`: a triangle-free supergraph of diameter `≤ 3`

FC `Erdos619.erdos_619.variants.add_edges_diam_three` asks that every connected triangle-free
graph `G` on a finite vertex type has a triangle-free supergraph `H ≥ G` with `H.ediam ≤ 3`.

We prove more: connectedness is not needed, and the diameter can be made `≤ 2`
(`exists_le_cliqueFree_ediam_le_two`). Since `V` is finite, there are finitely many graphs on
`V`, so some triangle-free `H ≥ G` is maximal among triangle-free graphs. In `H`, two distinct
non-adjacent vertices `u, v` have a common neighbour: otherwise `H ⊔ edge u v` would still be
triangle-free (`cliqueFree_sup_edge`), since any triangle in it uses the new edge `uv`, and its
third vertex would be a common neighbour of `u` and `v` in `H`. So `H.edist u v ≤ 2` for all
`u, v` (`edist_le_two_of_maximal`).
-/

namespace ErdosSwarm.Erdos619

open SimpleGraph

variable {V : Type*}

/-- If `u` and `v` have no common neighbour in a triangle-free graph `H`, then adding the edge
`uv` keeps it triangle-free. -/
theorem cliqueFree_sup_edge {H : SimpleGraph V} (hH : H.CliqueFree 3) {u v : V}
    (hc : ∀ w, ¬ (H.Adj u w ∧ H.Adj v w)) : (H ⊔ edge u v).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 ht
  simp only [sup_adj, edge_adj] at hab hac hbc
  -- The triangle `abc` in `H ⊔ edge u v` either avoids the new edge (a triangle of `H`) or
  -- uses it once, and then its third vertex is a common neighbour of `u` and `v` in `H`.
  rcases hab with hab | ⟨hab, hab'⟩ <;> rcases hac with hac | ⟨hac, hac'⟩ <;>
    rcases hbc with hbc | ⟨hbc, hbc'⟩
  · exact hH {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)
  · rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc a ⟨hab.symm, hac.symm⟩
    · exact hc a ⟨hac.symm, hab.symm⟩
  · rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc b ⟨hab, hbc.symm⟩
    · exact hc b ⟨hbc.symm, hab⟩
  · rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc c ⟨hac, hbc⟩
    · exact hc c ⟨hbc, hac⟩
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hac with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hac with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all

/-- In a graph that is maximal among triangle-free graphs, every two vertices are at
distance at most `2`. -/
theorem edist_le_two_of_maximal {H : SimpleGraph V}
    (hH : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) H) (u v : V) :
    H.edist u v ≤ 2 := by
  by_cases huv : u = v
  · simp [huv]
  by_cases hadj : H.Adj u v
  · rw [edist_eq_one_iff_adj.2 hadj]
    norm_num
  by_cases hc : ∀ w, ¬ (H.Adj u w ∧ H.Adj v w)
  · exfalso
    have hle : H ≤ H ⊔ edge u v := le_sup_left
    have hge := hH.2 (cliqueFree_sup_edge hH.1 hc) hle
    exact hadj (hge (by simp [sup_adj, edge_adj, huv]))
  simp only [not_forall, not_not] at hc
  obtain ⟨w, hw⟩ := hc
  exact le_of_eq (edist_eq_two_iff.2 ⟨huv, hadj, w, (H.mem_commonNeighbors).2 hw⟩)

/-- Every triangle-free graph on a finite vertex type has a triangle-free supergraph of
diameter at most `2`. -/
theorem exists_le_cliqueFree_ediam_le_two [Finite V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) : ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.ediam ≤ 2 := by
  obtain ⟨H, hGH, hH⟩ := Finite.exists_le_maximal (p := fun K : SimpleGraph V => K.CliqueFree 3) hG
  exact ⟨H, hGH, hH.1, ediam_le_of_edist_le (edist_le_two_of_maximal hH)⟩

/-- **Erdős #619, `variants.add_edges_diam_three`** (Erdős–Gyárfás–Ruszinkó): every connected
triangle-free graph on a finite vertex type has a triangle-free supergraph of diameter at most
`3`. -/
theorem add_edges_diam_three :
    type_of% @_root_.Erdos619.erdos_619.variants.add_edges_diam_three := by
  intro V _ G _ hG'
  obtain ⟨H, hGH, hH, hd⟩ := exists_le_cliqueFree_ediam_le_two G hG'
  exact ⟨H, hGH, hH, hd.trans (by norm_num)⟩

end ErdosSwarm.Erdos619
