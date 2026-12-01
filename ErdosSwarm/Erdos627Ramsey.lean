import Mathlib
import ErdosSwarm.Erdos627Count

/-!
# Erdős Problem 627: Erdős's 1947 lower bound for Ramsey numbers

If `2 * C(n, k) < 2 ^ C(k, 2)`, some graph on `n` vertices has no `k`-clique and no
independent `k`-set. The counting proof: among the `2 ^ C(n, 2)` edge sets, each `k`-set
of vertices is a clique in at most `2 ^ (C(n, 2) - C(k, 2))` of them, and independent in
as many again.
-/

namespace ErdosSwarm.Erdos627

open Finset

/-- Erdős (1947): a graph on `n` vertices with no clique and no independent set of size `k`,
whenever `2 * C(n, k) < 2 ^ C(k, 2)`. -/
theorem exists_cliqueFree_compl_cliqueFree (n k : ℕ) (h : 2 * n.choose k < 2 ^ k.choose 2) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  classical
  rcases lt_or_ge n k with hkn | hkn
  · exact ⟨⊥, SimpleGraph.cliqueFree_of_card_lt (by simpa using hkn),
      SimpleGraph.cliqueFree_of_card_lt (by simpa using hkn)⟩
  set U : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset with hU
  have hUc : U.card = n.choose 2 := by
    rw [hU, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  -- the pairs inside a vertex set
  let F : Finset (Fin n) → Finset (Sym2 (Fin n)) := fun t => t.offDiag.image Sym2.mk.uncurry
  have hFU : ∀ t, F t ⊆ U := by
    intro t e he
    simp only [F, mem_image, mem_offDiag] at he
    obtain ⟨⟨a, b⟩, ⟨-, -, hab⟩, rfl⟩ := he
    simpa [hU, SimpleGraph.mem_edgeFinset] using hab
  have hFc : ∀ t : Finset (Fin n), t.card = k → (F t).card = k.choose 2 := by
    intro t ht
    rw [← ht]; exact Sym2.card_image_offDiag t
  set S := (univ : Finset (Fin n)).powersetCard k
  let B : Finset (Finset (Sym2 (Fin n))) := S.biUnion fun t =>
    U.powerset.filter (F t ⊆ ·) ∪ U.powerset.filter (Disjoint (F t) ·)
  have hkU : k.choose 2 ≤ U.card := hUc ▸ Nat.choose_le_choose 2 hkn
  have hBc : B.card < U.powerset.card := by
    calc B.card ≤ ∑ t ∈ S, (U.powerset.filter (F t ⊆ ·) ∪
            U.powerset.filter (Disjoint (F t) ·)).card := card_biUnion_le
      _ ≤ ∑ t ∈ S, 2 * 2 ^ (U.card - k.choose 2) := by
          apply sum_le_sum
          intro t ht
          have htk : t.card = k := (mem_powersetCard.1 ht).2
          obtain ⟨h1, h2⟩ := card_filter_powerset U (F t) (hFU t)
          rw [hFc t htk] at h1 h2
          calc _ ≤ _ := card_union_le _ _
            _ = _ := by rw [h1, h2]; ring
      _ = n.choose k * 2 * 2 ^ (U.card - k.choose 2) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ < 2 ^ k.choose 2 * 2 ^ (U.card - k.choose 2) := by
          apply Nat.mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = U.powerset.card := by
          rw [card_powerset, ← pow_add, Nat.add_sub_cancel' hkU]
  obtain ⟨E, hEU, hEB⟩ : ∃ E ∈ U.powerset, E ∉ B := by
    by_contra! hc
    exact absurd (card_le_card (fun x hx => hc x hx)) (not_le.2 hBc)
  have hEU' : E ⊆ U := mem_powerset.1 hEU
  refine ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))), ?_, ?_⟩
  · intro t ht
    apply hEB
    rw [mem_biUnion]
    refine ⟨t, mem_powersetCard.2 ⟨subset_univ _, ht.2⟩, mem_union_left _ ?_⟩
    rw [mem_filter]
    refine ⟨hEU, ?_⟩
    intro e he
    simp only [F, mem_image, mem_offDiag] at he
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩ := he
    have := ht.1 ha hb hab
    rw [SimpleGraph.fromEdgeSet_adj] at this
    exact_mod_cast this.1
  · intro t ht
    apply hEB
    rw [mem_biUnion]
    refine ⟨t, mem_powersetCard.2 ⟨subset_univ _, ht.2⟩, mem_union_right _ ?_⟩
    rw [mem_filter]
    refine ⟨hEU, ?_⟩
    rw [disjoint_left]
    intro e he heE
    simp only [F, mem_image, mem_offDiag] at he
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩ := he
    have := ht.1 ha hb hab
    rw [SimpleGraph.compl_adj, SimpleGraph.fromEdgeSet_adj] at this
    exact this.2 ⟨by exact_mod_cast heE, hab⟩

end ErdosSwarm.Erdos627
