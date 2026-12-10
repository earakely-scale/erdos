import FormalConjectures.ErdosProblems.«1022»

/-!
# Erdős Problem 1022: `c_t < 2` for every `t`

`Erdos1022.SparseImpliesPropertyB t c` says: every finite family of sets of size `≥ t` in which every
nonempty `X` contains `< c·|X|` members has property B. We show this fails for every `t` once
`c ≥ 2` (`lt_two`), so no `c_t → ∞` works (`erdos_1022`).

The counterexample is a 2-degenerate hypergraph in the spirit of Wood's construction. Put `m = s + 1`
(with `s = t`). Take a base `B = Fin (2m - 1)` and, for every `m`-subset `T ⊆ B`, `m` new gadget
vertices `(T, j)`, `j < m`. The edges are `T ∪ {(T, j)}` for each `j` (`edgeA`) and the gadget
`{(T, j) : j < m}` itself (`edgeB`).
* Every edge has at least `m = t + 1` vertices (`le_card_of_mem_family`).
* No 2-colouring works (`not_hasPropertyB`): some colour `c` occurs on `m` base vertices `T`.
  Each edge `T ∪ {(T, j)}` then forces `(T, j)` to get the other colour, so the gadget of `T` is
  monochromatic.
* Sparsity (`card_filter_subset`): the edges inside `X` inject twice into the gadget vertices of `X`
  (`(T, j) ↦ (T, j)` and `T ↦ (T, 0)`), and `edgeA` edges need a base vertex in `X`. So `X`
  contains `< 2·|X|` edges, or none.
The family lives on a finite type `V s`, and is moved into `ℕ` along an embedding.
-/

namespace ErdosSwarm.Erdos1022

open Finset

variable (s : ℕ)

/-- The vertices: the base `Fin (2s+1)` and the gadget vertices `(T, j)`, `j < s + 1`. -/
abbrev V := Fin (2 * s + 1) ⊕ (Finset (Fin (2 * s + 1)) × Fin (s + 1))

/-- The `(s+1)`-subsets of the base. -/
def bases : Finset (Finset (Fin (2 * s + 1))) := powersetCard (s + 1) univ

/-- The edge `T ∪ {(T, j)}`. -/
def edgeA (p : Finset (Fin (2 * s + 1)) × Fin (s + 1)) : Finset (V s) :=
  insert (Sum.inr p) (p.1.map Function.Embedding.inl)

/-- The gadget edge `{(T, j) : j < s + 1}`. -/
def edgeB (T : Finset (Fin (2 * s + 1))) : Finset (V s) :=
  univ.map ⟨fun j => Sum.inr (T, j), fun a b h => by simpa using h⟩

/-- The family of all edges. -/
def family : Finset (Finset (V s)) :=
  ((bases s) ×ˢ univ).image (edgeA s) ∪ (bases s).image (edgeB s)

theorem mem_edgeA_self (p : Finset (Fin (2 * s + 1)) × Fin (s + 1)) :
    (Sum.inr p : V s) ∈ edgeA s p :=
  mem_insert_self _ _

theorem mem_edgeB (T : Finset (Fin (2 * s + 1))) (j : Fin (s + 1)) :
    (Sum.inr (T, j) : V s) ∈ edgeB s T := by
  simp only [edgeB, mem_map, mem_univ, true_and]
  exact ⟨j, rfl⟩

/-- Every edge has at least `s + 1` vertices. -/
theorem le_card_of_mem_family {A : Finset (V s)} (hA : A ∈ family s) : s + 1 ≤ #A := by
  simp only [family, mem_union, mem_image, mem_product, mem_univ, and_true] at hA
  rcases hA with ⟨p, hp, rfl⟩ | ⟨T, hT, rfl⟩
  · have hc : #p.1 = s + 1 := (mem_powersetCard.1 hp).2
    calc s + 1 = #(p.1.map (Function.Embedding.inl : _ ↪ V s)) := by rw [card_map, hc]
      _ ≤ #(edgeA s p) := card_le_card (subset_insert _ _)
  · simp [edgeB]

/-- The family has no proper 2-colouring. -/
theorem not_hasPropertyB : ¬ (family s).HasPropertyB := by
  rintro ⟨f, hf⟩
  have h2 : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := by decide
  obtain ⟨c, -, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset (Fin (2 * s + 1)))) (t := (univ : Finset (Fin 2)))
    (f := fun a => f (Sum.inl a)) (n := s) (fun a _ => mem_univ _)
    (by simp only [card_univ, Fintype.card_fin]; omega)
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hc)
  have hT : T ∈ bases s := mem_powersetCard.2 ⟨subset_univ _, hTcard⟩
  have hTc : ∀ a ∈ T, f (Sum.inl a) = c := fun a ha => (mem_filter.1 (hTsub ha)).2
  -- every gadget vertex of `T` avoids the colour `c`
  have hgad : ∀ j : Fin (s + 1), f (Sum.inr (T, j)) ≠ c := by
    intro j hj
    have hmem : edgeA s (T, j) ∈ family s :=
      mem_union_left _ (mem_image_of_mem _ (mem_product.2 ⟨hT, mem_univ _⟩))
    obtain ⟨x, hx, y, hy, hxy⟩ := hf _ hmem
    have hall : ∀ z ∈ edgeA s (T, j), f z = c := by
      intro z hz
      simp only [edgeA, mem_insert, mem_map, Function.Embedding.inl_apply] at hz
      rcases hz with rfl | ⟨a, ha, rfl⟩
      · exact hj
      · exact hTc a ha
    exact hxy ((hall x hx).trans (hall y hy).symm)
  have hmem : edgeB s T ∈ family s := mem_union_right _ (mem_image_of_mem _ hT)
  obtain ⟨x, hx, y, hy, hxy⟩ := hf _ hmem
  simp only [edgeB, mem_map, mem_univ, true_and] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact hxy (h2 _ _ c (hgad i) (hgad j))

/-- Sparsity: a vertex set `X` contains no edge, or fewer than `2·|X|` edges. -/
theorem card_filter_subset (X : Finset (V s)) :
    #((family s).filter (· ⊆ X)) = 0 ∨ #((family s).filter (· ⊆ X)) < 2 * #X := by
  have hX : #X = #X.toLeft + #X.toRight := (card_toLeft_add_card_toRight).symm
  -- `edgeA` edges inside `X`
  have hA : #((((bases s) ×ˢ univ).image (edgeA s)).filter (· ⊆ X)) ≤ #X.toRight := by
    rw [filter_image]
    refine card_image_le.trans (card_le_card ?_)
    intro p hp
    rw [mem_filter] at hp
    exact mem_toRight.2 (hp.2 (mem_edgeA_self s p))
  have hA0 : X.toLeft = ∅ →
      #((((bases s) ×ˢ univ).image (edgeA s)).filter (· ⊆ X)) = 0 := by
    intro hL
    rw [card_eq_zero, filter_eq_empty_iff]
    intro A hA hAX
    simp only [mem_image, mem_product, mem_univ, and_true] at hA
    obtain ⟨p, hp, rfl⟩ := hA
    have hc : #p.1 = s + 1 := (mem_powersetCard.1 hp).2
    obtain ⟨a, ha⟩ : p.1.Nonempty := by rw [← card_pos, hc]; omega
    have : (Sum.inl a : V s) ∈ X :=
      hAX (mem_insert_of_mem (mem_map_of_mem _ ha))
    have : a ∈ X.toLeft := mem_toLeft.2 this
    simp [hL] at this
  -- `edgeB` edges inside `X`
  have hB : #(((bases s).image (edgeB s)).filter (· ⊆ X)) ≤ #X.toRight := by
    rw [filter_image]
    refine card_image_le.trans (card_le_card_of_injOn (fun T => (T, 0)) ?_ ?_)
    · intro T hT
      rw [mem_coe, mem_filter] at hT
      exact mem_toRight.2 (hT.2 (mem_edgeB s T 0))
    · intro T _ T' _ h
      simpa using h
  have hsplit : #((family s).filter (· ⊆ X)) ≤
      #((((bases s) ×ˢ univ).image (edgeA s)).filter (· ⊆ X)) +
        #(((bases s).image (edgeB s)).filter (· ⊆ X)) := by
    rw [family, filter_union]
    exact card_union_le _ _
  by_cases hL : X.toLeft = ∅
  · have h0 := hA0 hL
    have hL0 : #X.toLeft = 0 := by rw [hL, card_empty]
    by_cases hR : #X.toRight = 0
    · left; omega
    · right; omega
  · right
    have : 0 < #X.toLeft := card_pos.2 (nonempty_iff_ne_empty.2 hL)
    omega

/-- **Erdős #1022, `c_t < 2`.** -/
theorem lt_two : ∀ (t : ℕ) (c : ℝ), Erdos1022.SparseImpliesPropertyB t c → c < 2 := by
  intro t c h
  by_contra! hc
  classical
  let e : V t ↪ ℕ := (Fintype.equivFin (V t)).toEmbedding.trans Fin.valEmbedding
  let φ : Finset (V t) ↪ Finset ℕ := (mapEmbedding e).toEmbedding
  have hφ : ∀ A, φ A = A.map e := fun A => mapEmbedding_apply
  apply not_hasPropertyB t
  have hB := h ((family t).map φ) ?_ ?_
  · obtain ⟨f, hf⟩ := hB
    refine ⟨f ∘ e, fun A hA => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hf _ (mem_map_of_mem _ hA)
    rw [hφ, mem_map] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨x', hx', y', hy', hxy⟩
  · intro A hA
    rw [mem_map] at hA
    obtain ⟨A', hA', rfl⟩ := hA
    rw [hφ, card_map]
    have := le_card_of_mem_family t hA'
    omega
  · intro X hXne
    let X' : Finset (V t) := X.preimage e e.injective.injOn
    have hcard : #((family t).map φ |>.hypergraphInduce X) = #((family t).filter (· ⊆ X')) := by
      unfold Finset.hypergraphInduce
      rw [filter_map, card_map]
      congr 1
      refine filter_congr fun A _ => ?_
      simp only [Function.comp_apply, hφ, subset_iff, mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, X', mem_preimage]
    have hX' : #X' ≤ #X :=
      card_le_card_of_injOn e (fun a ha => by simpa [X'] using ha) e.injective.injOn
    have hXpos : (0 : ℝ) < #X := by exact_mod_cast hXne.card_pos
    rw [hcard]
    rcases card_filter_subset t X' with h0 | hlt
    · rw [h0]; push_cast; nlinarith
    · have : (#((family t).filter (· ⊆ X')) : ℝ) < 2 * #X := by
        have : #((family t).filter (· ⊆ X')) < 2 * #X := by omega
        exact_mod_cast this
      nlinarith

/-- **Erdős #1022**: no `c_t → ∞` makes sparse families have property B. -/
theorem erdos_1022 :
    ¬ ∃ c : ℕ → ℝ, Filter.Tendsto c Filter.atTop Filter.atTop ∧
      ∀ t : ℕ, Erdos1022.SparseImpliesPropertyB t (c t) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨t, ht⟩ := (hc.eventually (Filter.eventually_ge_atTop 2)).exists
  exact absurd (lt_two t (c t) (h t)) (not_lt.2 ht)

end ErdosSwarm.Erdos1022
