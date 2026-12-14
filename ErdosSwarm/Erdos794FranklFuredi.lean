import ErdosSwarm.Erdos794

/-!
# Erdős Problem 794: the Frankl–Füredi seed

FC's `erdos_794.variants.frankl_furedi` asks for `K₄⁻`-free `3`-graphs (no `4` vertices spanning
`3` edges) of density `2/7 - ε`. The Frankl–Füredi construction iterates the blow-up of the
`2-(6,3,2)` design `ff6`: `10` triples on `Fin 6` in which every `4`-set spans exactly `2`
triples. This file does the first level.

* `ff6_isUniform`, `ff6_card`, `not_ff6_containsSubgraph`: the facts about `ff6`, by
  `decide +kernel`.
* `blowup π`: for any map `π : V → Fin 6` (the parts), the triples `e` with `π '' e ∈ ff6`
  (`π` is then injective on `e`). `not_blowup_containsSubgraph`: it is `K₄⁻`-free. Take `4`
  vertices `S`. If `π` is injective on `S`, the edges inside `S` map injectively to triples of
  `ff6` inside the `4`-set `π '' S`, and there are at most `2` of those. Otherwise two vertices
  `u ≠ v` of `S` share a part. No edge contains both, so every edge inside `S` is `S \ {u}` or
  `S \ {v}`.
* `exists_blowup`: on `Fin (6 * m)` with the parts of `finProdFinEquiv`, the map
  `(i, x, y, z) ↦ {(aᵢ, x), (bᵢ, y), (cᵢ, z)}` (where `ff6 = {{aᵢ, bᵢ, cᵢ}}`) injects
  `Fin 10 × Fin m × Fin m × Fin m` into the blow-up, so it has at least `10 m³` edges.
-/

namespace ErdosSwarm.Erdos794

open Finset

/-- The `2-(6,3,2)` design: every `4`-subset of `Fin 6` contains exactly two of its triples. -/
def ff6 : Finset (Finset (Fin 6)) :=
  {{0,1,2},{0,1,3},{0,2,4},{0,3,5},{0,4,5},{1,2,5},{1,3,4},{1,4,5},{2,3,4},{2,3,5}}

theorem ff6_isUniform : ff6.IsUniform 3 := by
  unfold Finset.IsUniform; decide +kernel

theorem ff6_card : ff6.card = 10 := by
  decide +kernel

theorem not_ff6_containsSubgraph : ¬ ff6.ContainsSubgraph 4 3 := by
  unfold Finset.ContainsSubgraph; decide +kernel

/-- The blow-up of `ff6` along the parts `π`: the triples whose parts form a triple of `ff6`. -/
def blowup {V : Type*} [Fintype V] [DecidableEq V] (π : V → Fin 6) : Finset (Finset V) :=
  (powersetCard 3 univ).filter (fun e => e.image π ∈ ff6)

theorem mem_blowup {V : Type*} [Fintype V] [DecidableEq V] {π : V → Fin 6} {e : Finset V} :
    e ∈ blowup π ↔ e.card = 3 ∧ e.image π ∈ ff6 := by
  simp [blowup, mem_powersetCard]

theorem blowup_isUniform {V : Type*} [Fintype V] [DecidableEq V] (π : V → Fin 6) :
    (blowup π).IsUniform 3 := fun _ he => (mem_blowup.mp he).1

/-- `π` is injective on every edge of the blow-up. -/
theorem injOn_of_mem_blowup {V : Type*} [Fintype V] [DecidableEq V] {π : V → Fin 6}
    {e : Finset V} (he : e ∈ blowup π) : Set.InjOn π e := by
  obtain ⟨h3, hff⟩ := mem_blowup.mp he
  exact Finset.card_image_iff.mp (by rw [ff6_isUniform _ hff, h3])

/-- The blow-up of `ff6` is `K₄⁻`-free. -/
theorem not_blowup_containsSubgraph {V : Type*} [Fintype V] [DecidableEq V] (π : V → Fin 6) :
    ¬ (blowup π).ContainsSubgraph 4 3 := by
  rintro ⟨S, hS, hk⟩
  have hF : #{e ∈ blowup π | e ⊆ S} ≤ 2 := by
    by_cases hinj : Set.InjOn π S
    · have h1 : #{e ∈ blowup π | e ⊆ S} ≤ #{t ∈ ff6 | t ⊆ S.image π} := by
        apply Finset.card_le_card_of_injOn (fun e => e.image π)
        · intro e he
          simp only [coe_filter, Set.mem_ofPred_eq] at he
          simp only [coe_filter, Set.mem_ofPred_eq]
          exact ⟨(mem_blowup.mp he.1).2, image_subset_image he.2⟩
        · intro e he e' he' hee
          simp only [coe_filter, Set.mem_ofPred_eq] at he he'
          simp only at hee
          have key : ∀ {s t : Finset V}, s ⊆ S → t ⊆ S → s.image π = t.image π → s ⊆ t := by
            intro s t hs ht hst x hx
            have hx' : π x ∈ t.image π := hst ▸ mem_image_of_mem π hx
            obtain ⟨y, hy, hyx⟩ := mem_image.mp hx'
            rw [hinj (ht hy) (hs hx) hyx] at hy
            exact hy
          exact Subset.antisymm (key he.2 he'.2 hee) (key he'.2 he.2 hee.symm)
      have h2 : #{t ∈ ff6 | t ⊆ S.image π} ≤ 2 := by
        have hc : (S.image π).card = 4 := by rw [card_image_of_injOn hinj, hS]
        by_contra h
        exact not_ff6_containsSubgraph ⟨S.image π, hc, by omega⟩
      omega
    · simp only [Set.InjOn, not_forall] at hinj
      obtain ⟨u, hu, v, hv, huv, hne⟩ := hinj
      have hsub : {e ∈ blowup π | e ⊆ S} ⊆ {S.erase u, S.erase v} := by
        intro e he
        obtain ⟨he, heS⟩ := mem_filter.mp he
        have he3 := (mem_blowup.mp he).1
        have hnot : ¬ (u ∈ e ∧ v ∈ e) := fun ⟨a, b⟩ => hne (injOn_of_mem_blowup he a b huv)
        have hcard : ∀ w ∈ S, w ∉ e → e = S.erase w := fun w hw hwe =>
          Finset.eq_of_subset_of_card_le
            (fun x hx => mem_erase.mpr ⟨fun h => hwe (h ▸ hx), heS hx⟩)
            (by rw [card_erase_of_mem hw, hS, he3])
        by_cases hue : u ∈ e
        · rw [hcard v hv (fun h => hnot ⟨hue, h⟩)]; simp
        · rw [hcard u hu hue]; simp
      exact (card_le_card hsub).trans card_le_two
  omega

/-- The triples of `ff6`, listed as `(aᵢ, bᵢ, cᵢ)`. -/
def ffA : Fin 10 → Fin 6 := ![0, 0, 0, 0, 0, 1, 1, 1, 2, 2]
/-- The middle vertices of the triples of `ff6`. -/
def ffB : Fin 10 → Fin 6 := ![1, 1, 2, 3, 4, 2, 3, 4, 3, 3]
/-- The last vertices of the triples of `ff6`. -/
def ffC : Fin 10 → Fin 6 := ![2, 3, 4, 5, 5, 5, 4, 5, 4, 5]

theorem ff_mem : ∀ i, ({ffA i, ffB i, ffC i} : Finset (Fin 6)) ∈ ff6 := by decide

theorem ff_distinct : ∀ i, ffA i ≠ ffB i ∧ ffA i ≠ ffC i ∧ ffB i ≠ ffC i := by decide

theorem ff_inj : ∀ i j, ({ffA i, ffB i, ffC i} : Finset (Fin 6)) = {ffA j, ffB j, ffC j} →
    i = j := by decide

/-- The level-one Frankl–Füredi hypergraph on `Fin (6 * m)`: `K₄⁻`-free with `10 m³` edges. -/
theorem exists_blowup (m : ℕ) : ∃ H : Finset (Finset (Fin (6 * m))), H.IsUniform 3 ∧
    ¬ H.ContainsSubgraph 4 3 ∧ 10 * m ^ 3 ≤ H.card := by
  let E : Fin 6 × Fin m ≃ Fin (6 * m) := finProdFinEquiv
  let π : Fin (6 * m) → Fin 6 := fun v => (E.symm v).1
  refine ⟨blowup π, blowup_isUniform π, not_blowup_containsSubgraph π, ?_⟩
  let φ : Fin 10 × Fin m × Fin m × Fin m → Finset (Fin (6 * m)) := fun q =>
    {E (ffA q.1, q.2.1), E (ffB q.1, q.2.2.1), E (ffC q.1, q.2.2.2)}
  have himage : ∀ q, (φ q).image π = {ffA q.1, ffB q.1, ffC q.1} := by
    intro q
    simp [φ, π, image_insert, image_singleton]
  have hmem : ∀ q, q ∈ (univ : Finset (Fin 10 × Fin m × Fin m × Fin m)) → φ q ∈ blowup π := by
    intro q _
    obtain ⟨hab, hac, hbc⟩ := ff_distinct q.1
    refine mem_blowup.mpr ⟨?_, himage q ▸ ff_mem q.1⟩
    rw [Finset.card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
      simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, not_and] <;>
      intro h <;> contradiction
  have hinj : Set.InjOn φ (univ : Finset (Fin 10 × Fin m × Fin m × Fin m)) := by
    rintro ⟨i, x, y, z⟩ _ ⟨j, x', y', z'⟩ _ hq
    have hij : i = j := ff_inj i j (by rw [← himage (i, x, y, z), ← himage (j, x', y', z'), hq])
    subst hij
    obtain ⟨hab, hac, hbc⟩ := ff_distinct i
    have hx : E (ffA i, x) ∈ φ (i, x', y', z') := hq ▸ by simp [φ]
    have hy : E (ffB i, y) ∈ φ (i, x', y', z') := hq ▸ by simp [φ]
    have hz : E (ffC i, z) ∈ φ (i, x', y', z') := hq ▸ by simp [φ]
    simp only [φ, mem_insert, mem_singleton, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hx hy hz
    have hx' : x = x' := by
      rcases hx with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [h, absurd h hab, absurd h hac]
    have hy' : y = y' := by
      rcases hy with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      exacts [absurd h.symm hab, h, absurd h hbc]
    have hz' : z = z' := by
      rcases hz with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      exacts [absurd h.symm hac, absurd h.symm hbc, h]
    rw [hx', hy', hz']
  have := Finset.card_le_card_of_injOn φ hmem hinj
  simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_succ, mul_assoc] using this

end ErdosSwarm.Erdos794
