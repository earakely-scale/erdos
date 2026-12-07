import ErdosSwarm.Erdos1182RamseyGe

/-!
# Erdős Problem 1182: Chvátal's theorem for `K₃`, and `F n ≥ n - 1`

FC's `Erdos1182.erdos_1182.variants.chvatal` (Chvátal 1977, research solved): every tree `T` on
`n` vertices is `3`-good, `R(K₃, T) = 2n - 1`; and `Erdos1182.erdos_1182.variants.F_ge_pred`:
`n - 1 ≤ F n` for `n ≥ 2`.

Proof. The lower bound `2n - 1 ≤ R(K₃, T)` is the accepted `ramsey_ge`. For the upper bound, let
`C` be any graph on `Fin (2n - 1)` with no triangle. If some vertex `x` has fewer than `n - 1`
neighbours in `Cᶜ`, it has at least `n` neighbours in `C`, and they are pairwise non-adjacent in
`C` (an edge would close a triangle with `x`), so they form a clique of `Cᶜ` that contains `T`.
Otherwise every vertex has degree at least `n - 1` in `Cᶜ`, and the tree embeds greedily
(`isTree_isContained_of_le_degree`: remove a leaf, embed the rest by induction, and send the leaf
to a free neighbour of its parent's image). So `2n - 1` is in the Ramsey set.

For `F_ge_pred`, a connected graph on `n` vertices with at most `n - 1` edges is a tree
(`isTree_iff_connected_and_card`), hence `3`-good, and `n - 1 ≤ n.choose 2` for `n ≥ 2`, so FC's
`le_F` applies.
-/

namespace ErdosSwarm.Erdos1182

open SimpleGraph

/-- Greedy embedding of trees: a tree on `m + 1` vertices is contained in every graph on a nonempty
finite vertex type whose degrees are all at least `m`. Induction on `m` by removing a leaf. -/
theorem isTree_isContained_of_le_degree (m : ℕ) :
    ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree → Nat.card V = m + 1 →
    ∀ {W : Type} [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ w, m ≤ H.degree w) → T.IsContained H := by
  induction m with
  | zero =>
    intro V _ T _ hV W _ _ H _ _
    have : Subsingleton V := (Nat.card_eq_one_iff_unique.1 hV).1
    obtain ⟨w₀⟩ := ‹Nonempty W›
    exact ⟨⟨⟨fun _ => w₀, fun {a b} h => absurd (Subsingleton.elim a b) h.ne⟩,
      fun a b _ => Subsingleton.elim a b⟩⟩
  | succ m ih =>
    intro V _ T hT hV W _ _ H _ hdeg
    classical
    have := Fintype.ofFinite V
    have : Nontrivial V := by
      rw [← Finite.one_lt_card_iff_nontrivial]
      omega
    obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hvu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.1 hv
    have huv : u ≠ v := hvu.ne.symm
    -- The tree with the leaf removed.
    have hT' : (T.induce ({v}ᶜ : Set V)).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
    have hcard : Nat.card ({v}ᶜ : Set V) = m + 1 := by
      rw [Nat.card_coe_set_eq]
      exact Set.ncard_compl_of_ncard_eq_add _ (by rw [Set.ncard_singleton, hV])
    obtain ⟨f'⟩ := ih (T.induce ({v}ᶜ : Set V)) hT' hcard H (fun w => (hdeg w).trans' (by omega))
    -- A free neighbour of the image of `u`.
    let g : ({v}ᶜ : Set V) → W := f'.toHom
    have hg : Function.Injective g := f'.injective
    set a := g ⟨u, huv⟩ with ha
    have himg : (Finset.univ.image g).card = m + 1 := by
      rw [Finset.card_image_of_injOn (fun x _ y _ h => hg h), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard]
    have hfree : ∃ w ∈ H.neighborFinset a, w ∉ Finset.univ.image g := by
      by_contra! hall
      have hsub : H.neighborFinset a ⊆ (Finset.univ.image g).erase a := by
        intro w hw
        refine Finset.mem_erase.2 ⟨?_, hall w hw⟩
        rintro rfl
        exact ((H.mem_neighborFinset _ _).1 hw).ne rfl
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), himg,
        card_neighborFinset_eq_degree] at this
      have := hdeg a
      omega
    obtain ⟨w, hwa, hwS⟩ := hfree
    rw [mem_neighborFinset] at hwa
    have hw : ∀ x : ({v}ᶜ : Set V), g x ≠ w := fun x hx =>
      hwS (hx ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    -- Extend `f'` by sending the leaf to `w`.
    let f : V → W := fun x => if h : x = v then w else g ⟨x, h⟩
    have hfv : f v = w := dif_pos rfl
    have hfx : ∀ x (h : x ≠ v), f x = g ⟨x, h⟩ := fun x h => dif_neg h
    have hleaf : ∀ y, T.Adj v y → y = u := fun y hy => huniq y hy
    refine ⟨⟨⟨f, fun {x y} hxy => ?_⟩, fun x y hxy => ?_⟩⟩
    · by_cases hx : x = v
      · subst hx
        obtain rfl := hleaf y hxy
        rw [hfv, hfx _ huv]
        exact hwa.symm
      by_cases hy : y = v
      · subst hy
        obtain rfl := hleaf x hxy.symm
        rw [hfv, hfx _ huv]
        exact hwa
      rw [hfx x hx, hfx y hy]
      exact f'.toHom.map_adj (by simpa using hxy)
    · change f x = f y at hxy
      by_cases hx : x = v <;> by_cases hy : y = v
      · rw [hx, hy]
      · subst hx
        exact absurd ((hfx y hy).symm.trans (hxy.symm.trans hfv)) (hw _)
      · subst hy
        exact absurd ((hfx x hx).symm.trans (hxy.trans hfv)) (hw _)
      · rw [hfx x hx, hfx y hy] at hxy
        exact congrArg Subtype.val (hg hxy)

/-- Three pairwise adjacent vertices give a triangle. -/
theorem top_three_isContained_of_adj {N : ℕ} {C : SimpleGraph (Fin N)} {x y z : Fin N}
    (hxy : C.Adj x y) (hxz : C.Adj x z) (hyz : C.Adj y z) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C :=
  (not_cliqueFree_iff_top_isContained 3).1 fun h =>
    h {x, y, z} (is3Clique_triple_iff.2 ⟨hxy, hxz, hyz⟩)

/-- Every graph on `Fin n` is contained in a graph with a clique on at least `n` vertices. -/
theorem isContained_of_clique {n : ℕ} (G : SimpleGraph (Fin n)) {W : Type} {H : SimpleGraph W}
    (S : Finset W) (hS : n ≤ S.card) (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H.Adj x y) :
    G.IsContained H := by
  let e : Fin n ↪ W :=
    (Fin.castLEEmb hS).trans (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
  have he : ∀ a, e a ∈ S := fun a => (S.equivFin.symm _).2
  exact ⟨⟨⟨e, fun {a b} hab => hcl _ (he a) _ (he b) (e.injective.ne hab.ne)⟩, e.injective⟩⟩

/-- **Chvátal's theorem for `K₃`.** Every colouring of `Fin (2n - 1)` has a triangle in the first
colour or a copy of a given tree on `n` vertices in the second. If some vertex `x` has fewer than
`n - 1` neighbours in `Cᶜ`, its at least `n` neighbours in `C` form a clique of `Cᶜ` (an edge of
`C` among them would close a triangle). Otherwise every degree of `Cᶜ` is at least `n - 1` and the
tree embeds greedily. -/
theorem top_three_or_tree {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (C : SimpleGraph (Fin (2 * n - 1))) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ T.IsContained Cᶜ := by
  classical
  obtain ⟨x₀⟩ := hT.connected.nonempty
  have hn : 0 < n := x₀.pos
  by_cases htri : (⊤ : SimpleGraph (Fin 3)).IsContained C
  · exact Or.inl htri
  right
  by_cases hlow : ∃ x, Cᶜ.degree x + 1 < n
  · obtain ⟨x, hx⟩ := hlow
    refine isContained_of_clique T (C.neighborFinset x) ?_ ?_
    · rw [card_neighborFinset_eq_degree]
      have := C.degree_compl (v := x)
      simp only [Fintype.card_fin] at this
      have := C.degree_lt_card_verts x
      simp only [Fintype.card_fin] at this
      omega
    · intro y hy z hz hyz
      rw [mem_neighborFinset] at hy hz
      exact (compl_adj C y z).2 ⟨hyz, fun h => htri (top_three_isContained_of_adj hy hz h)⟩
  · have : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, by omega⟩⟩
    refine isTree_isContained_of_le_degree (n - 1) T hT ?_ Cᶜ fun w => ?_
    · simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    · have := hlow
      simp only [not_exists, not_lt] at this
      have := this w
      omega

/-- **Erdős #1182, Chvátal's theorem for `K₃`.** Every tree `T` on `n` vertices is `3`-good:
`R(K₃, T) = 2n - 1`. -/
theorem chvatal {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    _root_.Erdos1182.IsTriangleGood T :=
  le_antisymm (Nat.sInf_le fun C => top_three_or_tree T hT C) (ramsey_ge T hT.connected)

/-- **Erdős #1182, `F n ≥ n - 1`.** A connected graph on `n` vertices with at most `n - 1` edges is
a tree, hence `3`-good by `chvatal`. -/
theorem F_ge_pred {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ _root_.Erdos1182.F n := by
  refine _root_.Erdos1182.le_F ?_ fun G hG hq => chvatal G ?_
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
    have hk : k + 2 - 1 = k + 1 := by omega
    rw [hk]
    nlinarith
  · rw [isTree_iff_connected_and_card]
    refine ⟨hG, ?_⟩
    have := hG.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at this ⊢
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at this ⊢
    omega

end ErdosSwarm.Erdos1182
