import ErdosSwarm.Erdos20Product

/-!
# Two odd cliques as a sunflower obstruction

The edges of two disjoint complete graphs on `2 * d + 1` vertices form a family
of `2 * d * (2 * d + 1)` pairs. At most `2 * d` of them contain a given vertex.
A matching takes at most `d` edges from each clique since its edges have disjoint
endpoints. These two counts exclude every sunflower with `2 * d + 1` petals
when `d ≥ 1`. The product inequality extends the construction to every even rank.
-/

namespace ErdosSwarm.Erdos20

open Finset
open Function (Embedding)

variable {α : Type*}

/-- The edges in two disjoint copies of the complete graph on `2 * d + 1` vertices. -/
def twoOddCliques (d : ℕ) :
    Finset (Finset (Fin (2 * d + 1) ⊕ Fin (2 * d + 1))) :=
  let vertices := (univ : Finset (Fin (2 * d + 1)))
  (vertices.map Embedding.inl).powersetCard 2 ∪ (vertices.map Embedding.inr).powersetCard 2

private theorem disjoint_pair_families {L R : Finset α} (hLR : Disjoint L R) :
    Disjoint (L.powersetCard 2) (R.powersetCard 2) := by
  refine disjoint_left.mpr fun e heL heR => ?_
  obtain ⟨hL, hc⟩ := mem_powersetCard.mp heL
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < e.card)
  exact disjoint_left.mp hLR (hL hx) ((mem_powersetCard.mp heR).1 hx)

/-- The two cliques contribute the same binomial coefficient to the edge count. -/
theorem twoOddCliques_card (d : ℕ) : (twoOddCliques d).card = 2 * d * (2 * d + 1) := by
  unfold twoOddCliques
  rw [card_union_of_disjoint (disjoint_pair_families (disjoint_map_inl_map_inr _ _))]
  simp only [card_powersetCard, card_map, card_univ, Fintype.card_fin]
  calc
    _ = (2 * d + 1) * (2 * d) := by
      simpa only [Nat.choose_one_right, Nat.reduceAdd, Nat.mul_two] using
        (Nat.add_one_mul_choose_eq (2 * d) 1).symm
    _ = _ := Nat.mul_comm _ _

/-- Every edge has two distinct endpoints. -/
theorem twoOddCliques_uniform {d : ℕ} {e} (he : e ∈ twoOddCliques d) : e.card = 2 := by
  rcases mem_union.mp he with h | h <;> exact (mem_powersetCard.mp h).2

variable [DecidableEq α]

private theorem endpoints_of_matching {G : Finset (Finset α)} {V : Finset α}
    (hsub : G ⊆ V.powersetCard 2) (hdisj : (G : Set (Finset α)).PairwiseDisjoint id) :
    G.card * 2 ≤ V.card := by
  calc
    G.card * 2 = ∑ _e ∈ G, 2 := by simp
    _ = ∑ e ∈ G, e.card := sum_congr rfl fun e he => (mem_powersetCard.mp (hsub he)).2.symm
    _ = (G.biUnion id).card := (card_biUnion hdisj).symm
    _ ≤ V.card := card_le_card (biUnion_subset.mpr fun e he => (mem_powersetCard.mp (hsub he)).1)

private theorem star_card_le {G : Finset (Finset α)} {V W : Finset α} {x : α}
    (hsub : G ⊆ V.powersetCard 2 ∪ W.powersetCard 2) (hstar : ∀ e ∈ G, x ∈ e)
    (hxV : x ∈ V) (hxW : x ∉ W) : G.card ≤ V.card - 1 := by
  have hfilter : G ⊆ (V.powersetCard 2).filter ({x} ⊆ ·) := by
    intro e he
    refine mem_filter.mpr ⟨?_, singleton_subset_iff.mpr (hstar e he)⟩
    rcases mem_union.mp (hsub he) with h | h
    · exact h
    · exact (hxW ((mem_powersetCard.mp h).1 (hstar e he))).elim
  have hc := card_filter_powersetCard_subset {x} V 2 (singleton_subset_iff.mpr hxV) (by simp)
  exact (card_le_card hfilter).trans_eq (by
    simpa only [card_singleton, Nat.reduceSub, Nat.choose_one_right] using hc)

private theorem no_sunflower_in_two_cliques {d : ℕ} (hd : 1 ≤ d) {L R : Finset α}
    (hL : L.card = 2 * d + 1) (hR : R.card = 2 * d + 1) (hLR : Disjoint L R)
    {G : Finset (Finset α)} (hG : G ⊆ L.powersetCard 2 ∪ R.powersetCard 2)
    (hc : G.card = 2 * d + 1) {K : Finset α}
    (hK : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) : False := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have hdisj : (G : Set (Finset α)).PairwiseDisjoint id :=
      fun A hA B hB hne => disjoint_iff_inter_eq_empty.mpr (hK A hA B hB hne)
    have side (V : Finset α) (hV : V.card = 2 * d + 1) :
        (G ∩ V.powersetCard 2).card ≤ d := by
      have h := endpoints_of_matching (G := G ∩ V.powersetCard 2) inter_subset_right
        (fun _ he _ hf hne => hdisj (mem_inter.mp he).1 (mem_inter.mp hf).1 hne)
      omega
    have cover : G ⊆ (G ∩ L.powersetCard 2) ∪ (G ∩ R.powersetCard 2) := by
      intro e he
      rcases mem_union.mp (hG he) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨he, h⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨he, h⟩)
    have hsum := (card_le_card cover).trans (card_union_le _ _)
    have hleft := side L hL
    have hright := side R hR
    omega
  · have hstar (A : Finset α) (hA : A ∈ G) : x ∈ A := by
      obtain ⟨B, hB, hne⟩ := exists_mem_ne (by omega : 1 < G.card) A
      exact (mem_inter.mp ((hK A hA B hB hne.symm) ▸ hx)).1
    obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < G.card)
    rcases mem_union.mp (hG hA) with h | h
    · have hxl := (mem_powersetCard.mp h).1 (hstar A hA)
      have hsize := star_card_le hG hstar hxl (disjoint_left.mp hLR hxl)
      omega
    · have hxr := (mem_powersetCard.mp h).1 (hstar A hA)
      have hswap : G ⊆ R.powersetCard 2 ∪ L.powersetCard 2 := by rwa [union_comm]
      have hsize := star_card_le hswap hstar hxr (disjoint_left.mp hLR.symm hxr)
      omega

/-- With empty kernel, each odd clique can supply at most `d` petals. With a
nonempty kernel, all the petals contain one vertex, of degree `2 * d`. -/
theorem twoOddCliques_no_sunflower {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ G ⊆ twoOddCliques d, G.card = 2 * d + 1 ∧
      ∃ K, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  rintro ⟨G, hG, hc, K, hK⟩
  apply no_sunflower_in_two_cliques hd _ _ (disjoint_map_inl_map_inr _ _) hG hc hK <;> simp

/-- Two disjoint odd cliques improve the transversal lower bound in rank two. -/
theorem odd_cliques_lt_f_two (d : ℕ) (hd : 1 ≤ d) :
    2 * d * (2 * d + 1) < _root_.Erdos20.f 2 (2 * d + 1) := by
  classical
  let T := twoOddCliques d
  let V := Fin (2 * d + 1) ⊕ Fin (2 * d + 1)
  let F := ((↑) : Finset V → Set V) '' (T : Set _)
  have hu : ∀ A ∈ F, A.ncard = 2 := by
    rintro _ ⟨e, he, rfl⟩
    rw [Set.ncard_coe_finset, twoOddCliques_uniform he]
  apply (lt_f_iff_exists_sunflower_free (by decide) (by omega)).mpr
  refine ⟨V, F, hu, ?_, ?_⟩
  · change _ ≤ (((↑) : Finset V → Set V) '' (T : Set _)).ncard
    rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
      twoOddCliques_card]
  · rintro ⟨S, hSF, hSc, K, hK⟩
    obtain ⟨G, hGc, hGmem⟩ := exists_finset_family (by decide : 0 < 2)
      (by omega : 0 < S.ncard) (fun A hA => hu A (hSF hA))
    apply twoOddCliques_no_sunflower hd
    refine ⟨G, ?_, hGc.trans hSc, K.toFinset, ?_⟩
    · intro e he
      obtain ⟨a, ha, h⟩ := hSF ((hGmem e).mp he)
      exact Finset.coe_injective h ▸ ha
    · intro A hA B hB hne
      apply Finset.coe_injective
      simpa only [Finset.coe_inter, Set.coe_toFinset] using
        hK ((hGmem A).mp hA) ((hGmem B).mp hB) (Finset.coe_injective.ne hne)

/-- Taking products of the rank-two construction gives the bound in every positive even rank. -/
theorem odd_cliques_pow_lt_f (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) :
    (2 * d * (2 * d + 1)) ^ r < _root_.Erdos20.f (2 * r) (2 * d + 1) := by
  have hseed := odd_cliques_lt_f_two d hd
  have hpow := pred_f_pow_le_pred_f_mul (n := 2) (k := 2 * d + 1) (by decide) (by omega) hr
  have hbase : 2 * d * (2 * d + 1) ≤ _root_.Erdos20.f 2 (2 * d + 1) - 1 := by omega
  have hle := (Nat.pow_le_pow_left hbase r).trans hpow
  have hpos := pow_pos (Nat.mul_pos (by omega : 0 < 2 * d) (by omega : 0 < 2 * d + 1)) r
  omega

end ErdosSwarm.Erdos20
