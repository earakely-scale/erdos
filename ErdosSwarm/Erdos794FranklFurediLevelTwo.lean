import ErdosSwarm.Erdos794FranklFuredi

/-!
# Erdős Problem 794: the Frankl–Füredi construction, level two

`ErdosSwarm/Erdos794FranklFuredi.lean` does level one of the Frankl–Füredi iteration for FC's
`erdos_794.variants.frankl_furedi`: the blow-up `blowup π` of the `2-(6,3,2)` design `ff6` along
parts `π : V → Fin 6` is `K₄⁻`-free (no `4` vertices span `3` edges). Level two adds, inside each
outer part, the blow-up along a second map `σ`:
`blowupTwo π σ = blowup π ∪ {e ∈ blowup σ | π is constant on e}`.

* `not_blowup_union_containsSubgraph`: for any `3`-uniform, `K₄⁻`-free `H` whose edges each lie
  inside one part of `π`, `blowup π ∪ H` is still `K₄⁻`-free. Take `4` vertices `S`. An edge
  `e ∈ H` and an edge `f ∈ blowup π` inside `S` have `|e ∩ f| = 6 - |e ∪ f| ≥ 2`. Two common
  vertices share a part (they lie in `e`) but `π` is injective on `f`, a contradiction. So the
  edges inside `S` all come from `blowup π` or all from `H`, and each family alone has at most
  `2` there.
* `blowupTwo_isUniform`, `not_blowupTwo_containsSubgraph`: level two is `3`-uniform and
  `K₄⁻`-free (the case `H = {e ∈ blowup σ | π is constant on e}`).
* `card_blowupTwo`: the two families are disjoint (`π` takes `3` values on a `blowup π` edge and
  one value on an inner edge), so the edge count is additive.
-/

namespace ErdosSwarm.Erdos794

open Finset

/-- Level two of the Frankl–Füredi construction: the blow-up along `π`, plus the blow-up along
`σ` inside each part of `π`. -/
def blowupTwo {V : Type*} [Fintype V] [DecidableEq V] (π σ : V → Fin 6) : Finset (Finset V) :=
  blowup π ∪ (blowup σ).filter (fun e => ∀ x ∈ e, ∀ y ∈ e, π x = π y)

/-- Adding a `K₄⁻`-free `3`-graph inside the parts of `π` keeps `blowup π` `K₄⁻`-free. -/
theorem not_blowup_union_containsSubgraph {V : Type*} [Fintype V] [DecidableEq V] (π : V → Fin 6)
    {H : Finset (Finset V)} (hH : H.IsUniform 3) (hH4 : ¬ H.ContainsSubgraph 4 3)
    (hπ : ∀ e ∈ H, ∀ x ∈ e, ∀ y ∈ e, π x = π y) : ¬ (blowup π ∪ H).ContainsSubgraph 4 3 := by
  rintro ⟨S, hS, hk⟩
  have hA : #{e ∈ blowup π | e ⊆ S} ≤ 2 := by
    by_contra h
    exact not_blowup_containsSubgraph π ⟨S, hS, by omega⟩
  have hB : #{e ∈ H | e ⊆ S} ≤ 2 := by
    by_contra h
    exact hH4 ⟨S, hS, by omega⟩
  rw [filter_union] at hk
  have hdis : {e ∈ blowup π | e ⊆ S} = ∅ ∨ {e ∈ H | e ⊆ S} = ∅ := by
    by_contra h
    rw [not_or] at h
    obtain ⟨f, hf⟩ := nonempty_iff_ne_empty.mpr h.1
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr h.2
    rw [mem_filter] at hf he
    have hf3 := (mem_blowup.mp hf.1).1
    have he3 := hH e he.1
    have hu : (e ∪ f).card ≤ 4 := hS ▸ card_le_card (union_subset he.2 hf.2)
    have hi := card_union_add_card_inter e f
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (e ∩ f).card by omega)
    rw [mem_inter] at hx hy
    exact hxy (injOn_of_mem_blowup hf.1 hx.2 hy.2 (hπ e he.1 x hx.1 y hy.1))
  rcases hdis with h | h
  · rw [h, empty_union] at hk; omega
  · rw [h, union_empty] at hk; omega

theorem blowupTwo_isUniform {V : Type*} [Fintype V] [DecidableEq V] (π σ : V → Fin 6) :
    (blowupTwo π σ).IsUniform 3 := by
  intro e he
  rcases mem_union.mp he with h | h
  · exact blowup_isUniform π e h
  · exact blowup_isUniform σ e (mem_filter.mp h).1

/-- Level two of the Frankl–Füredi construction is `K₄⁻`-free. -/
theorem not_blowupTwo_containsSubgraph {V : Type*} [Fintype V] [DecidableEq V] (π σ : V → Fin 6) :
    ¬ (blowupTwo π σ).ContainsSubgraph 4 3 := by
  refine not_blowup_union_containsSubgraph π (fun e he => blowup_isUniform σ e (mem_filter.mp he).1)
    ?_ (fun e he => (mem_filter.mp he).2)
  rintro ⟨S, hS, hk⟩
  refine not_blowup_containsSubgraph σ ⟨S, hS, hk.trans (card_le_card ?_)⟩
  exact filter_subset_filter _ (filter_subset _ _)

/-- The edge count of level two is additive: the inner edges are not edges of `blowup π`. -/
theorem card_blowupTwo {V : Type*} [Fintype V] [DecidableEq V] (π σ : V → Fin 6) :
    (blowupTwo π σ).card =
      (blowup π).card + ((blowup σ).filter (fun e => ∀ x ∈ e, ∀ y ∈ e, π x = π y)).card := by
  rw [blowupTwo, card_union_of_disjoint]
  rw [disjoint_left]
  intro e he he'
  obtain ⟨-, hc⟩ := mem_filter.mp he'
  obtain ⟨h3, hff⟩ := mem_blowup.mp he
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < e.card)
  have hsub : e.image π ⊆ {π x} := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    rw [mem_singleton]
    exact hc y hy x hx
  have := card_le_card hsub
  rw [ff6_isUniform _ hff, card_singleton] at this
  omega

end ErdosSwarm.Erdos794
