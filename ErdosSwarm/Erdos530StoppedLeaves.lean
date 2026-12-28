import ErdosSwarm.Erdos530Gap93.FinalCensus
import ErdosSwarm.Erdos530LabelClass

/-!
# Erdős #530 P9et — Final leaves satisfy the stopping conditions

The Gap93 refiner works over the naturals. The label bounds in `Erdos530LabelClass` use
`IsStopped` on the integers (see `BARRIER.md` §2). This module connects the two descriptions
using the proof by cc-amber-ibis in the P9et task thread.

* `exists_isStopped_of_mem_leavesT` takes the stored triples as witnesses. For positive `L`,
  the degree, triple and active four-set bounds are `L`, `8L²` and `16L²`, respectively.
* `ncard_edgeFree_four_le` bounds the number of edge-free additive four-sets by `1024 |U| L³`
  for `L ≥ 1024`, where `U` is the live set.

Both counts use the same fact. Sorting an additive four-set gives a quadruple whose outer
and inner pairs have equal sums. Mapping its entries back to the integers recovers the set.
This lets us apply `runT_terminal_bounds` and `final_quadruples` directly.

No bound for Erdős #530 changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap.Refinement.Accounting
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds runT runT_storedFaces runT_terminal_bounds
  final_quadruples)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)

/-- The graph of a leaf, moved to `ℤ`. -/
def leafGraph (P : Leaf) : SimpleGraph ℤ := P.graph.map (Nat.castEmbedding : ℕ ↪ ℤ)

/-- The live set of a leaf, moved to `ℤ`. -/
def leafLive (P : Leaf) : Finset ℤ := P.live.map Nat.castEmbedding

private lemma leafGraph_adj {P : Leaf} {a b : ℕ} :
    (leafGraph P).Adj (a : ℤ) (b : ℤ) ↔ P.graph.Adj a b :=
  SimpleGraph.map_adj_apply (f := (Nat.castEmbedding : ℕ ↪ ℤ))

private lemma mem_leafLive {P : Leaf} {x : ℤ} : x ∈ leafLive P ↔ ∃ a ∈ P.live, (a : ℤ) = x := by
  simp [leafLive]

private lemma ncard_le_of_image {α β : Type*} {S : Set β} (T : Finset α) (g : α → β)
    (h : ∀ y ∈ S, ∃ x ∈ T, g x = y) : S.ncard ≤ #T := by
  have h1 : S ⊆ g '' (T : Set α) := fun y hy => h y hy
  refine (Set.ncard_le_ncard h1 (T.finite_toSet.image g)).trans ?_
  exact (Set.ncard_image_le T.finite_toSet).trans (Set.ncard_coe_finset T).le

/-- Four distinct naturals with `p + q = r + t`, in increasing order. -/
private lemma exists_sorted {U : Finset ℕ} {p q r t : ℕ} (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U)
    (ht : t ∈ U) (h1 : p ≠ q) (h2 : r ≠ t) (h3 : p ≠ r) (h4 : p ≠ t) (hs : p + q = r + t) :
    ∃ k ∈ additiveQuadruples U, ({k.1, k.2.1, k.2.2.1, k.2.2.2} : Finset ℕ) = {p, q, r, t} := by
  wlog h : p < q generalizing p q
  · obtain ⟨k, hk, e⟩ := this hq hp h1.symm (by omega) (by omega) (by omega) (by omega)
    exact ⟨k, hk, e.trans (insert_comm q p _)⟩
  wlog h' : r < t generalizing r t
  · obtain ⟨k, hk, e⟩ := this ht hr h2.symm h4 h3 (by omega) (by omega)
    exact ⟨k, hk, e.trans (by rw [pair_comm t r])⟩
  rcases lt_or_gt_of_ne h3 with h5 | h5
  · refine ⟨(p, r, t, q), mem_additiveQuadruples.2 ⟨hp, hr, ht, hq, h5, h', by omega, hs⟩, ?_⟩
    ext x; simp only [mem_insert, mem_singleton]; tauto
  · refine ⟨(r, p, q, t), mem_additiveQuadruples.2 ⟨hr, hp, hq, ht, h5, h, by omega, hs.symm⟩, ?_⟩
    ext x; simp only [mem_insert, mem_singleton]; tauto

/-- An additive four-set of the live set comes from a quadruple of naturals. -/
private lemma exists_quadruple {P : Leaf} {A : Finset ℤ} (hA : IsAdditiveFour A)
    (hU : A ⊆ leafLive P) : ∃ k ∈ additiveQuadruples P.live,
      ({k.1, k.2.1, k.2.2.1, k.2.2.2} : Finset ℕ).map (Nat.castEmbedding : ℕ ↪ ℤ) = A := by
  obtain ⟨u, v, w, z, rfl, hcard, hs⟩ := hA
  obtain ⟨p, hp, rfl⟩ := mem_leafLive.1 (hU (show u ∈ _ by simp))
  obtain ⟨q, hq, rfl⟩ := mem_leafLive.1 (hU (show v ∈ _ by simp))
  obtain ⟨r, hr, rfl⟩ := mem_leafLive.1 (hU (show w ∈ _ by simp))
  obtain ⟨t, ht, rfl⟩ := mem_leafLive.1 (hU (show z ∈ _ by simp))
  have e : ({(p : ℤ), (q : ℤ), (r : ℤ), (t : ℤ)} : Finset ℤ) =
      ({p, q, r, t} : Finset ℕ).map (Nat.castEmbedding : ℕ ↪ ℤ) := by simp
  rw [e, card_map] at hcard
  have hne : p ≠ q ∧ r ≠ t ∧ p ≠ r ∧ p ≠ t := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert hcard <;>
      simp only [insert_eq_of_mem, mem_insert, mem_singleton, true_or, or_true] <;>
      intro hcard <;>
      exact absurd hcard (ne_of_lt (lt_of_le_of_lt card_le_three (by norm_num)))
  obtain ⟨k, hk, h⟩ := exists_sorted hp hq hr ht hne.1 hne.2.1 hne.2.2.1 hne.2.2.2
    (by exact_mod_cast hs)
  exact ⟨k, hk, by rw [h, e]⟩

/-- **The refiner's final leaves are stopped.** -/
theorem exists_isStopped_of_mem_leavesT {C : Finset ℕ} {L : ℕ} (hL : 0 < L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) :
    ∃ R, IsStopped (leafGraph P) (leafLive P) R L (8 * L ^ 2) (16 * L ^ 2) := by
  classical
  obtain ⟨I, _, rfl⟩ := mem_image.mp hP
  have ht : 0 < (Thresholds.final L).pairTriples := by dsimp [Thresholds.final]; positivity
  have ha : 0 < (Thresholds.final L).pairActive := by dsimp [Thresholds.final]; positivity
  have hst := runT_storedFaces C (Thresholds.final L) (fun _ f => decide (f ⊆ I)) ht ha (steps C)
  obtain ⟨b1, -, b3, b4, -⟩ :=
    runT_terminal_bounds C (Thresholds.final L) (fun _ f => decide (f ⊆ I)) ht ha
  change ∃ R, IsStopped (leafGraph (runT C (Thresholds.final L) (fun _ f => decide (f ⊆ I))
    (steps C)).1.leaf) (leafLive (runT C (Thresholds.final L) (fun _ f => decide (f ⊆ I))
    (steps C)).1.leaf) R L (8 * L ^ 2) (16 * L ^ 2)
  generalize (runT C (Thresholds.final L) (fun _ f => decide (f ⊆ I)) (steps C)).1 = s at *
  let φ : Finset ℕ → Finset ℤ := fun θ => θ.map Nat.castEmbedding
  refine ⟨s.triples.image φ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := mem_leafLive.1 hx
    refine (ncard_le_of_image (s.live.filter (s.leaf.graph.Adj a)) (fun b : ℕ => (b : ℤ)) ?_).trans
      (Erdos530Gap96.live_degree_le_of_bounded s b1 a)
    rintro y ⟨hy, hadj⟩
    obtain ⟨b, hb, rfl⟩ := mem_leafLive.1 hy
    exact ⟨b, mem_filter.2 ⟨hb, leafGraph_adj.1 hadj⟩, rfl⟩
  · intro θ hθ
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hθ
    exact (card_map _).trans (hst.triples t ht).2
  · intro x hx
    obtain ⟨a, -, rfl⟩ := mem_leafLive.1 hx
    refine (ncard_le_of_image (incident s.triples {a}) φ ?_).trans (b3 {a} (card_singleton a))
    rintro θ ⟨hθ, hxθ⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hθ
    refine ⟨t, mem_filter.2 ⟨ht, singleton_subset_iff.2 ?_⟩, rfl⟩
    simpa [φ] using hxθ
  -- With no edge and no stored triple, the four-set is active at this pair.
  · intro x hx y hy hxy _
    obtain ⟨a, -, rfl⟩ := mem_leafLive.1 hx
    obtain ⟨b, -, rfl⟩ := mem_leafLive.1 hy
    have hab : a ≠ b := fun e => hxy (congrArg _ e)
    refine (ncard_le_of_image (incident (active s) {a, b}) φ ?_).trans (b4 {a, b} (card_pair hab))
    rintro Q ⟨hQ, hU, hxQ, hyQ, hE, hR⟩
    obtain ⟨k, hk, rfl⟩ := exists_quadruple hQ hU
    refine ⟨_, mem_filter.2 ⟨mem_filter.2 ⟨mem_image.2 ⟨k, hk, rfl⟩, ?_⟩, ?_⟩, rfl⟩
    · intro t ht hsub
      rcases mem_union.1 ht with ht | ht
      · obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 (hst.edges t ht).2
        refine hE c (mem_map_of_mem _ (hsub (by simp))) d (mem_map_of_mem _ (hsub (by simp))) ?_
        exact leafGraph_adj.2 ⟨hcd, ht⟩
      · exact hR (φ t) (mem_image_of_mem φ ht) (map_subset_map.2 hsub)
    · intro c hc
      rcases mem_insert.1 hc with rfl | hc
      · exact (mem_map' (Nat.castEmbedding : ℕ ↪ ℤ)).1 hxQ
      · rw [mem_singleton.1 hc]
        exact (mem_map' (Nat.castEmbedding : ℕ ↪ ℤ)).1 hyQ

/-- Few additive four-sets of a final leaf have no edge. -/
theorem ncard_edgeFree_four_le {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) :
    {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ leafLive P ∧
      ∀ a ∈ A, ∀ b ∈ A, ¬ (leafGraph P).Adj a b}.ncard ≤ 1024 * #(leafLive P) * L ^ 3 := by
  classical
  have h : (edgeFreeQuadruples P.graph P.live).card ≤ 1024 * #P.live * L ^ 3 := by
    exact_mod_cast final_quadruples hL hP (Finset.Subset.refl _)
  rw [leafLive, card_map]
  refine (ncard_le_of_image (edgeFreeQuadruples P.graph P.live) (fun k =>
    ({k.1, k.2.1, k.2.2.1, k.2.2.2} : Finset ℕ).map (Nat.castEmbedding : ℕ ↪ ℤ)) ?_).trans h
  rintro A ⟨hA, hU, hE⟩
  obtain ⟨k, hk, rfl⟩ := exists_quadruple hA hU
  refine ⟨k, mem_filter.2 ⟨hk, ?_⟩, rfl⟩
  intro x hx y hy _ hadj
  exact hE x (mem_map_of_mem _ (mem_coe.1 hx)) y (mem_map_of_mem _ (mem_coe.1 hy))
    (leafGraph_adj.2 hadj)

end ErdosSwarm.Erdos530HPerfect
