import ErdosSwarm.Erdos530Gap.Kernel

/-!
# Deleting one vertex and the vertex cover number

The discrete input of Lemma 2 (graph exponential moment) in
`experiments/erdos530/upper-threshold/NOTES.md` §5. For a finite graph `G` and a vertex `v`,
write `G − v` for `G.induce {v}ᶜ`.

* `vertexCoverNum_induce_compl_le`: `τ(G − v) ≤ τ(G)`, since a cover of `G` restricted to
  `V ∖ {v}` covers `G − v`.
* `vertexCoverNum_le_induce_compl_add_one`: `τ(G) ≤ τ(G − v) + 1`, since a cover of `G − v`
  together with `v` covers `G`.
* `card_cover_lowering_le`: at most `2 τ(G)` vertices `v` have `τ(G − v) < τ(G)`. Every such
  vertex lies in the set `W` of the accepted `exists_vertexCover_kernel`: if `v ∉ W` then
  `G[W]` is an induced subgraph of `G − v`, so `τ(G − v) ≥ τ(G[W]) = τ(G)`.

Lean-checked and unconditional; supporting lemmas, not bounds on `ℓ(N)`.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Monotonicity of the vertex cover number under taking induced subgraphs, in `ℕ`. -/
theorem vertexCoverNum_induce_toNat_mono {s t : Set V} (h : s ⊆ t) :
    (G.induce s).vertexCoverNum.toNat ≤ (G.induce t).vertexCoverNum.toNat :=
  ENat.toNat_le_toNat (G.induceHomOfLE h).isContained.vertexCoverNum_le_vertexCoverNum
    vertexCoverNum_ne_top_of_finite

/-- Deleting a vertex does not increase the vertex cover number. -/
theorem vertexCoverNum_induce_compl_le (v : V) :
    (G.induce ({v}ᶜ : Set V)).vertexCoverNum.toNat ≤ G.vertexCoverNum.toNat :=
  ENat.toNat_le_toNat (Embedding.induce ({v}ᶜ : Set V)).isContained.vertexCoverNum_le_vertexCoverNum
    vertexCoverNum_ne_top_of_finite

/-- Deleting a vertex lowers the vertex cover number by at most one. -/
theorem vertexCoverNum_le_induce_compl_add_one (v : V) :
    G.vertexCoverNum.toNat ≤ (G.induce ({v}ᶜ : Set V)).vertexCoverNum.toNat + 1 := by
  obtain ⟨c, hc, hcov⟩ := (G.induce ({v}ᶜ : Set V)).vertexCoverNum_exists
  have hcover : G.IsVertexCover (insert v (Subtype.val '' c)) := by
    intro a b hab
    by_cases ha : a = v
    · exact Or.inl (Set.mem_insert_iff.mpr (Or.inl ha))
    by_cases hb : b = v
    · exact Or.inr (Set.mem_insert_iff.mpr (Or.inl hb))
    have hadj : (G.induce ({v}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by simpa using hab
    rcases hcov hadj with h | h
    · exact Or.inl (Set.mem_insert_of_mem _ ⟨_, h, rfl⟩)
    · exact Or.inr (Set.mem_insert_of_mem _ ⟨_, h, rfl⟩)
  have hle : G.vertexCoverNum ≤ (G.induce ({v}ᶜ : Set V)).vertexCoverNum + 1 := by
    calc G.vertexCoverNum ≤ (insert v (Subtype.val '' c)).encard := hcover.vertexCoverNum_le
      _ ≤ (Subtype.val '' c).encard + 1 := Set.encard_insert_le _ _
      _ = c.encard + 1 := by rw [Subtype.val_injective.encard_image]
      _ = _ := by rw [hc]
  have hne : (G.induce ({v}ᶜ : Set V)).vertexCoverNum ≠ ⊤ := vertexCoverNum_ne_top_of_finite
  calc G.vertexCoverNum.toNat
      ≤ ((G.induce ({v}ᶜ : Set V)).vertexCoverNum + 1).toNat :=
        ENat.toNat_le_toNat hle (by simp [hne])
    _ = _ := by rw [ENat.toNat_add hne (by simp)]; rfl

/-- At most `2 τ(G)` vertices lower the vertex cover number when deleted: all of them lie in
the kernel of `exists_vertexCover_kernel`. -/
theorem card_cover_lowering_le :
    (Finset.univ.filter fun v : V =>
        (G.induce ({v}ᶜ : Set V)).vertexCoverNum.toNat < G.vertexCoverNum.toNat).card
      ≤ 2 * G.vertexCoverNum.toNat := by
  obtain ⟨W, hW, hτ⟩ := exists_vertexCover_kernel G
  refine le_trans (card_le_card fun v hv => ?_) hW
  rw [mem_filter] at hv
  by_contra hvW
  have hsub : (W : Set V) ⊆ ({v}ᶜ : Set V) := by
    intro w hw
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    exact hvW hw
  have := vertexCoverNum_induce_toNat_mono G hsub
  rw [hτ] at this
  omega

end ErdosSwarm.Erdos530Gap
