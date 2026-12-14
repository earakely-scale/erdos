import ErdosSwarm.Erdos794FranklFuredi

/-!
# Erdős Problem 794: the balanced Frankl–Füredi blow-up has exactly `10 m³` edges

`ErdosSwarm.Erdos794.exists_blowup` proves only `10 * m ^ 3 ≤ H.card`, through the injection
`(i, x, y, z) ↦ {(aᵢ, x), (bᵢ, y), (cᵢ, z)}` (where `ff6 = {{aᵢ, bᵢ, cᵢ}}`). This file shows
that the injection is onto, which gives the exact edge counts.

* `exists_ff_eq`: every triple of `ff6` is `{ffA i, ffB i, ffC i}` for some `i` (`decide`).
* `card_blowup_fst`: with the parts `Prod.fst` on `Fin 6 × W`, the blow-up has exactly
  `10 |W|³` edges. Onto: for an edge `e`, take `i` with `e.image Prod.fst = {aᵢ, bᵢ, cᵢ}` and
  the points `(aᵢ, x)`, `(bᵢ, y)`, `(cᵢ, z)` of `e` above them. Their image triple lies in `e`
  and has `3` elements, so it is `e`.
* `card_blowup_fin`: the same count `10 m³` on `Fin (6 * m)` with the parts of
  `finProdFinEquiv`, by transporting the blow-up along the equivalence (`card_blowup_comp_equiv`).
-/

namespace ErdosSwarm.Erdos794

open Finset

/-- Every triple of `ff6` is one of the listed triples `{ffA i, ffB i, ffC i}`. -/
theorem exists_ff_eq : ∀ t ∈ ff6, ∃ i, t = ({ffA i, ffB i, ffC i} : Finset (Fin 6)) := by
  decide

/-- The blow-up of `ff6` along the parts `Prod.fst` on `Fin 6 × W` has exactly `10 |W|³` edges. -/
theorem card_blowup_fst (W : Type*) [Fintype W] [DecidableEq W] :
    (blowup (Prod.fst : Fin 6 × W → Fin 6)).card = 10 * Fintype.card W ^ 3 := by
  let φ : Fin 10 × W × W × W → Finset (Fin 6 × W) := fun q =>
    {(ffA q.1, q.2.1), (ffB q.1, q.2.2.1), (ffC q.1, q.2.2.2)}
  have himage : ∀ q, (φ q).image Prod.fst = {ffA q.1, ffB q.1, ffC q.1} := by
    intro q
    simp [φ, image_insert, image_singleton]
  have hcard : ∀ q, (φ q).card = 3 := by
    intro q
    obtain ⟨hab, hac, hbc⟩ := ff_distinct q.1
    rw [Finset.card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
      simp only [ne_eq, Prod.mk.injEq, not_and] <;>
      intro h <;> contradiction
  have hmem : Set.MapsTo φ (univ : Finset (Fin 10 × W × W × W))
      (blowup (Prod.fst : Fin 6 × W → Fin 6) : Set (Finset (Fin 6 × W))) := by
    intro q _
    exact mem_blowup.mpr ⟨hcard q, himage q ▸ ff_mem q.1⟩
  have hinj : Set.InjOn φ (univ : Finset (Fin 10 × W × W × W)) := by
    rintro ⟨i, x, y, z⟩ _ ⟨j, x', y', z'⟩ _ hq
    have hij : i = j := ff_inj i j (by rw [← himage (i, x, y, z), ← himage (j, x', y', z'), hq])
    subst hij
    obtain ⟨hab, hac, hbc⟩ := ff_distinct i
    have hx : (ffA i, x) ∈ φ (i, x', y', z') := hq ▸ by simp [φ]
    have hy : (ffB i, y) ∈ φ (i, x', y', z') := hq ▸ by simp [φ]
    have hz : (ffC i, z) ∈ φ (i, x', y', z') := hq ▸ by simp [φ]
    simp only [φ, mem_insert, mem_singleton, Prod.mk.injEq] at hx hy hz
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
  have hsurj : Set.SurjOn φ (univ : Finset (Fin 10 × W × W × W))
      (blowup (Prod.fst : Fin 6 × W → Fin 6) : Set (Finset (Fin 6 × W))) := by
    intro e he
    obtain ⟨he3, hff⟩ := mem_blowup.mp he
    obtain ⟨i, hi⟩ := exists_ff_eq _ hff
    have hA : ffA i ∈ e.image Prod.fst := by rw [hi]; simp
    have hB : ffB i ∈ e.image Prod.fst := by rw [hi]; simp
    have hC : ffC i ∈ e.image Prod.fst := by rw [hi]; simp
    obtain ⟨a, ha, hai⟩ := mem_image.mp hA
    obtain ⟨b, hb, hbi⟩ := mem_image.mp hB
    obtain ⟨c, hc, hci⟩ := mem_image.mp hC
    refine ⟨(i, a.2, b.2, c.2), by simp, ?_⟩
    have hsub : φ (i, a.2, b.2, c.2) ⊆ e := by
      intro p hp
      simp only [φ, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rwa [← hai]
      · rwa [← hbi]
      · rwa [← hci]
    exact Finset.eq_of_subset_of_card_le hsub (by rw [he3, hcard])
  rw [← Finset.card_nbij φ hmem hinj hsurj]
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_succ, mul_assoc]

/-- Relabelling the vertices along an equivalence does not change the size of the blow-up. -/
theorem card_blowup_comp_equiv {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] (F : V ≃ U) (π : U → Fin 6) :
    (blowup (π ∘ F)).card = (blowup π).card := by
  refine Finset.card_equiv F.finsetCongr (fun e => ?_)
  simp only [mem_blowup, Equiv.finsetCongr_apply, map_eq_image, image_image,
    Equiv.coe_toEmbedding, card_image_of_injective _ F.injective]

/-- The level-one Frankl–Füredi hypergraph on `Fin (6 * m)` (parts from `finProdFinEquiv`) has
exactly `10 m³` edges. -/
theorem card_blowup_fin (m : ℕ) :
    (blowup (fun v : Fin (6 * m) => (finProdFinEquiv.symm v).1)).card = 10 * m ^ 3 := by
  have h := card_blowup_comp_equiv (finProdFinEquiv.symm : Fin (6 * m) ≃ Fin 6 × Fin m)
    Prod.fst
  rw [card_blowup_fst, Fintype.card_fin] at h
  exact h

end ErdosSwarm.Erdos794
