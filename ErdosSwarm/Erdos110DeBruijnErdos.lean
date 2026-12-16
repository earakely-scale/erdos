import Mathlib
import FormalConjectures.ErdosProblems.«110»

/-!
# Erdős #110 `variants.de_bruijn_erdos`: finite subgraphs of every chromatic number

FC `Erdos110.erdos_110.variants.de_bruijn_erdos` states that a graph `G` with infinite chromatic
number has, for every `n ≥ 1`, a finite subgraph `H` with chromatic number exactly `n`.

Proof, via the de Bruijn–Erdős compactness theorem (Mathlib's
`SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom`):

* Write `n = k + 1`. `G` is not `k`-colourable, so by compactness some finite subgraph `S` of `G` is
  not `k`-colourable (`exists_finite_not_colorable`).
* Among the finite subgraphs that are not `k`-colourable, take one, `T`, with the fewest vertices
  (strong induction on `T.verts.ncard`). `T` has a vertex `v`, and deleting `v` leaves a
  `k`-colourable graph. Giving `v` a new colour colours `T` with `k + 1` colours
  (`colorable_succ_of_deleteVerts`), so `χ(T) = k + 1`.
-/

namespace ErdosSwarm.Erdos110DeBruijnErdos

open SimpleGraph

universe u

/-- de Bruijn–Erdős: a graph that is not `k`-colourable has a finite subgraph that is not
`k`-colourable. -/
theorem exists_finite_not_colorable {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : ¬ G.Colorable k) : ∃ S : G.Subgraph, S.verts.Finite ∧ ¬ S.coe.Colorable k := by
  by_contra hne
  push Not at hne
  exact h (nonempty_hom_of_forall_finite_subgraph_hom fun S hS => (hne S hS).some)

/-- If deleting a vertex `v` from a subgraph `T` leaves a `k`-colourable graph, then `T` is
`k + 1`-colourable: give `v` the new colour. -/
theorem colorable_succ_of_deleteVerts {V : Type u} {G : SimpleGraph V} {T : G.Subgraph} {k : ℕ}
    (v : V) (h : (T.deleteVerts {v}).coe.Colorable k) : T.coe.Colorable (k + 1) := by
  classical
  obtain ⟨c⟩ := h
  refine ⟨Coloring.mk (fun w => if hw : (w : V) = v then Fin.last k
    else (c ⟨w, by simpa [Subgraph.deleteVerts_verts] using And.intro w.2 hw⟩).castSucc) ?_⟩
  intro a b hab heq
  have hab' : T.Adj a b := hab
  by_cases ha : (a : V) = v <;> by_cases hb : (b : V) = v
  · exact hab'.ne (ha.trans hb.symm)
  · rw [dif_pos ha, dif_neg hb] at heq
    exact (Fin.castSucc_lt_last _).ne' heq
  · rw [dif_neg ha, dif_pos hb] at heq
    exact (Fin.castSucc_lt_last _).ne heq
  · rw [dif_neg ha, dif_neg hb] at heq
    refine c.valid ?_ (Fin.castSucc_injective _ heq)
    show (T.deleteVerts {v}).Adj a b
    rw [Subgraph.deleteVerts_adj]
    exact ⟨a.2, by simpa using ha, b.2, by simpa using hb, hab'⟩

/-- **Erdős #110, `variants.de_bruijn_erdos`.** A graph with infinite chromatic number has, for
every `n ≥ 1`, a finite subgraph with chromatic number exactly `n`. -/
theorem de_bruijn_erdos : type_of% @_root_.Erdos110.erdos_110.variants.de_bruijn_erdos.{u} := by
  intro V G hG n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hnc : ¬ G.Colorable k := fun hk => (chromaticNumber_ne_top_iff_exists.2 ⟨k, hk⟩) hG
  obtain ⟨S, hSfin, hSnc⟩ := exists_finite_not_colorable hnc
  suffices key : ∀ m : ℕ, ∀ T : G.Subgraph, T.verts.Finite → T.verts.ncard = m →
      ¬ T.coe.Colorable k →
      ∃ H : G.Subgraph, H.verts.Finite ∧ H.coe.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) from
    key _ S hSfin rfl hSnc
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro T hTfin hTm hTnc
    by_cases hdel : ∃ v ∈ T.verts, ¬ (T.deleteVerts {v}).coe.Colorable k
    · obtain ⟨v, hv, hvnc⟩ := hdel
      refine ih _ ?_ (T.deleteVerts {v}) ?_ rfl hvnc
      · rw [← hTm, Subgraph.deleteVerts_verts]
        exact Set.ncard_sdiff_singleton_lt_of_mem hv hTfin
      · rw [Subgraph.deleteVerts_verts]
        exact hTfin.subset Set.sdiff_subset
    · push Not at hdel
      have hne : T.verts.Nonempty := by
        by_contra h0
        rw [Set.not_nonempty_iff_eq_empty] at h0
        have : IsEmpty T.verts := by rw [h0]; infer_instance
        exact hTnc ⟨Coloring.mk isEmptyElim fun {a} => isEmptyElim a⟩
      obtain ⟨v, hv⟩ := hne
      refine ⟨T, hTfin, le_antisymm ?_ ?_⟩
      · exact (colorable_succ_of_deleteVerts v (hdel v hv)).chromaticNumber_le
      · have hlt : (k : ℕ∞) < T.coe.chromaticNumber :=
          not_le.1 fun h => hTnc (chromaticNumber_le_iff_colorable.1 h)
        push_cast
        exact (ENat.add_one_le_iff (ENat.natCast_ne_top k)).2 hlt

end ErdosSwarm.Erdos110DeBruijnErdos
