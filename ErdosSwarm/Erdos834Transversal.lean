import FormalConjectures.ErdosProblems.«834»

/-!
# Erdős #834 `parts.i`: a transversal-critical `3`-graph has a vertex of degree at most `6`

FC `Erdos834.erdos_834.parts.i` says there is no `3`-uniform `H` on `Fin n` with transversal
number exactly `3` such that deleting any edge leaves a `2`-transversal, while every vertex has
degree at least `7`. (Li [Li25] proves this; the argument below is elementary.)

For each edge `e`, take a transversal `T e` of `H.erase e` with at most `2` points. It misses `e`,
or it would be a `2`-transversal of `H` (`exists_private_transversal`).

* Two edges of `H` through three distinct points are equal (`eq_of_three`). So if edges through
  fixed points `x ≠ u` are all met by a set `T` avoiding `x` and `u`, then there are at most `|T|`
  of them (`card_le_of_cover`).
* Codegree: fix `x`, and let `E` be the edges through `x`. If `f ∈ E` contains `u`, then
  `T f` meets the other edges of `E` through `u`, so at most `3` edges of `E` contain `u`.
* Pick `f₀ ∈ E`. The other edges of `E` meet `T f₀`, which has at most `2` points, each on at
  most `3` of them. So `|E| ≤ 7`, and if `|E| = 7` then `T f₀ = {s, t}`, where `s` and `t` each lie
  on exactly `3` edges of `E` and no edge of `E` contains both.
* Take `f₁ ∈ E` through `s`. If `t ∈ T f₁`, the other point of `T f₁` must meet the two other
  edges through `s`. Otherwise `T f₁` meets the three edges through `t`. Both exceed `|T f₁| ≤ 2`.

So every vertex of such an `H` has degree at most `6` (`degree_le_six`), and `parts_i` follows.
-/

namespace ErdosSwarm.Erdos834

open Finset

variable {n : ℕ}

/-- Two edges of a `3`-uniform family that both contain three distinct points are equal. -/
theorem eq_of_three {H : Finset (Finset (Fin n))} (hU : H.IsUniform 3) {x u p : Fin n}
    (hxu : x ≠ u) (hxp : x ≠ p) (hup : u ≠ p) {f g : Finset (Fin n)} (hf : f ∈ H) (hg : g ∈ H)
    (hxf : x ∈ f) (huf : u ∈ f) (hpf : p ∈ f) (hxg : x ∈ g) (hug : u ∈ g) (hpg : p ∈ g) :
    f = g := by
  have h3 : ({x, u, p} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxu, hxp]), card_pair hup]
  have hsf : ({x, u, p} : Finset (Fin n)) ⊆ f := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hsg : ({x, u, p} : Finset (Fin n)) ⊆ g := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have e1 := eq_of_subset_of_card_le hsf (by rw [hU f hf, h3])
  have e2 := eq_of_subset_of_card_le hsg (by rw [hU g hg, h3])
  rw [← e1, ← e2]

/-- Edges of a `3`-uniform family through two fixed points `x ≠ u`, each met by a set `T` that
avoids `x` and `u`, number at most `|T|`. -/
theorem card_le_of_cover {H : Finset (Finset (Fin n))} (hU : H.IsUniform 3) {x u : Fin n}
    (hxu : x ≠ u) {F : Finset (Finset (Fin n))} {T : Finset (Fin n)} (hFH : F ⊆ H)
    (hF : ∀ g ∈ F, x ∈ g ∧ u ∈ g) (hxT : x ∉ T) (huT : u ∉ T)
    (hT : ∀ g ∈ F, ∃ p ∈ T, p ∈ g) : F.card ≤ T.card := by
  classical
  choose p hpT hpg using hT
  let q : Finset (Fin n) → Fin n := fun g => if h : g ∈ F then p g h else x
  have hq : ∀ g (hg : g ∈ F), q g = p g hg := fun g hg => dif_pos hg
  refine card_le_card_of_injOn q (fun g hg => (hq g hg).symm ▸ hpT g hg) ?_
  intro g₁ hg₁ g₂ hg₂ h
  have hg₁' : g₁ ∈ F := hg₁
  have hg₂' : g₂ ∈ F := hg₂
  have hp1 := hpg g₁ hg₁'
  have hp2 := hpg g₂ hg₂'
  have hpT1 := hpT g₁ hg₁'
  have h' : p g₁ hg₁' = p g₂ hg₂' := by rw [← hq, ← hq]; exact h
  rw [h'] at hp1 hpT1
  exact eq_of_three hU hxu (fun e => hxT (e ▸ hpT1)) (fun e => huT (e ▸ hpT1)) (hFH hg₁')
    (hFH hg₂') (hF g₁ hg₁').1 (hF g₁ hg₁').2 hp1 (hF g₂ hg₂').1 (hF g₂ hg₂').2 hp2

/-- In an edge-critical family with no `2`-transversal, the `2`-transversal of `H.erase e` misses
`e` and meets every other edge. -/
theorem exists_private_transversal {H : Finset (Finset (Fin n))}
    (hτ2 : ¬ (H : Set (Finset (Fin n))).HasFiniteTransversal 2)
    (hcrit : ∀ e ∈ H, (H.erase e : Set (Finset (Fin n))).HasFiniteTransversal 2) {e : Finset (Fin n)}
    (he : e ∈ H) :
    ∃ T : Finset (Fin n), T.card ≤ 2 ∧ (∀ v ∈ T, v ∉ e) ∧ ∀ g ∈ H, g ≠ e → ∃ v ∈ T, v ∈ g := by
  obtain ⟨T, hTc, hTg⟩ := hcrit e he
  have hmem : ∀ g ∈ H, g ≠ e → ∃ v ∈ T, v ∈ g := fun g hg hge =>
    hTg g (by simp [hge, hg])
  refine ⟨T, hTc, ?_, hmem⟩
  intro v hv hve
  apply hτ2
  refine ⟨T, hTc, fun g hg => ?_⟩
  have hg' : g ∈ H := mem_coe.mp hg
  by_cases hge : g = e
  · exact ⟨v, hv, hge ▸ hve⟩
  · exact hmem g hg' hge

/-- In a `3`-uniform family with no `2`-transversal in which deleting any edge leaves a
`2`-transversal, every vertex has degree at most `6`. -/
theorem degree_le_six {H : Finset (Finset (Fin n))} (hU : H.IsUniform 3)
    (hτ2 : ¬ (H : Set (Finset (Fin n))).HasFiniteTransversal 2)
    (hcrit : ∀ e ∈ H, (H.erase e : Set (Finset (Fin n))).HasFiniteTransversal 2) (x : Fin n) :
    H.hypergraphDegree x ≤ 6 := by
  classical
  have hT := fun e (he : e ∈ H) => exists_private_transversal hτ2 hcrit he
  choose! T hTc hTe hTg using hT
  set E := H.filter (fun f => x ∈ f) with hE
  have hEH : E ⊆ H := filter_subset _ _
  have hxE : ∀ f ∈ E, x ∈ f := fun f hf => (mem_filter.mp hf).2
  change E.card ≤ 6
  by_contra! h7
  -- codegree at most 3
  have hcod : ∀ u, u ≠ x → (E.filter (fun f => u ∈ f)).card ≤ 3 := by
    intro u hux
    rcases (E.filter (fun f => u ∈ f)).eq_empty_or_nonempty with h | ⟨f, hf⟩
    · simp [h]
    have hfE := (mem_filter.mp hf).1
    have hfH := hEH hfE
    have hc := card_le_of_cover hU hux.symm (F := (E.filter (fun f => u ∈ f)).erase f)
      (T := T f) (fun g hg => hEH (mem_filter.mp (mem_of_mem_erase hg)).1)
      (fun g hg => ⟨hxE g (mem_filter.mp (mem_of_mem_erase hg)).1,
        (mem_filter.mp (mem_of_mem_erase hg)).2⟩)
      (fun h => hTe f hfH x h (hxE f hfE)) (fun h => hTe f hfH u h (mem_filter.mp hf).2)
      (fun g hg => hTg f hfH g (hEH (mem_filter.mp (mem_of_mem_erase hg)).1)
        (ne_of_mem_erase hg))
    rw [card_erase_of_mem hf] at hc
    have := hTc f hfH
    omega
  -- the edges of `E` other than `f₀` all meet `T f₀`
  obtain ⟨f₀, hf₀⟩ : E.Nonempty := card_pos.mp (by omega)
  have hf₀H := hEH hf₀
  have hxT0 : x ∉ T f₀ := fun h => hTe f₀ hf₀H x h (hxE f₀ hf₀)
  have hsub : E.erase f₀ ⊆ (T f₀).biUnion (fun u => E.filter (fun f => u ∈ f)) := by
    intro g hg
    obtain ⟨v, hv, hvg⟩ := hTg f₀ hf₀H g (hEH (mem_of_mem_erase hg)) (ne_of_mem_erase hg)
    exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_of_mem_erase hg, hvg⟩⟩
  have hsum : ∑ u ∈ T f₀, (E.filter (fun f => u ∈ f)).card ≤ ∑ _u ∈ T f₀, 3 :=
    sum_le_sum fun u hu => hcod u (fun h => hxT0 (h ▸ hu))
  have hcE := (card_le_card hsub).trans (card_biUnion_le.trans hsum)
  rw [card_erase_of_mem hf₀, sum_const, smul_eq_mul] at hcE
  have hT0 := hTc f₀ hf₀H
  obtain ⟨s, t, hst, hT0st⟩ := card_eq_two.mp (by omega : (T f₀).card = 2)
  have hsx : s ≠ x := fun h => hxT0 (h ▸ by simp [hT0st])
  have htx : t ≠ x := fun h => hxT0 (h ▸ by simp [hT0st])
  set Es := E.filter (fun f => s ∈ f) with hEs
  set Et := E.filter (fun f => t ∈ f) with hEt
  have hs3 : Es.card ≤ 3 := hcod s hsx
  have ht3 : Et.card ≤ 3 := hcod t htx
  have hsub' : E.erase f₀ ⊆ Es ∪ Et := by
    intro g hg
    have := hsub hg
    rw [hT0st, biUnion_insert, singleton_biUnion] at this
    exact this
  have hu := card_le_card hsub'
  rw [card_erase_of_mem hf₀] at hu
  have hui := card_union_add_card_inter Es Et
  have hinter : Es ∩ Et = ∅ := card_eq_zero.mp (by omega)
  have hdisj : ∀ g ∈ Es, t ∉ g := fun g hg htg => by
    have : g ∈ Es ∩ Et := mem_inter.mpr ⟨hg, mem_filter.mpr ⟨(mem_filter.mp hg).1, htg⟩⟩
    rw [hinter] at this
    exact absurd this (notMem_empty g)
  -- an edge through `s`
  obtain ⟨f₁, hf₁⟩ : Es.Nonempty := card_pos.mp (by omega)
  have hf₁E := (mem_filter.mp hf₁).1
  have hf₁H := hEH hf₁E
  have hsf₁ : s ∈ f₁ := (mem_filter.mp hf₁).2
  have htf₁ : t ∉ f₁ := hdisj f₁ hf₁
  have hxT1 : x ∉ T f₁ := fun h => hTe f₁ hf₁H x h (hxE f₁ hf₁E)
  have hsT1 : s ∉ T f₁ := fun h => hTe f₁ hf₁H s h hsf₁
  have hT1 := hTc f₁ hf₁H
  by_cases htT1 : t ∈ T f₁
  · have hc := card_le_of_cover hU hsx.symm (F := Es.erase f₁) (T := (T f₁).erase t)
      (fun g hg => hEH (mem_filter.mp (mem_of_mem_erase hg)).1)
      (fun g hg => ⟨hxE g (mem_filter.mp (mem_of_mem_erase hg)).1,
        (mem_filter.mp (mem_of_mem_erase hg)).2⟩)
      (fun h => hxT1 (mem_of_mem_erase h)) (fun h => hsT1 (mem_of_mem_erase h))
      (fun g hg => by
        obtain ⟨v, hv, hvg⟩ := hTg f₁ hf₁H g (hEH (mem_filter.mp (mem_of_mem_erase hg)).1)
          (ne_of_mem_erase hg)
        refine ⟨v, mem_erase.mpr ⟨fun hvt => ?_, hv⟩, hvg⟩
        exact hdisj g (mem_of_mem_erase hg) (hvt ▸ hvg))
    rw [card_erase_of_mem hf₁, card_erase_of_mem htT1] at hc
    omega
  · have hc := card_le_of_cover hU htx.symm (F := Et) (T := T f₁)
      (fun g hg => hEH (mem_filter.mp hg).1)
      (fun g hg => ⟨hxE g (mem_filter.mp hg).1, (mem_filter.mp hg).2⟩) hxT1 htT1
      (fun g hg => hTg f₁ hf₁H g (hEH (mem_filter.mp hg).1)
        (fun h => htf₁ (h ▸ (mem_filter.mp hg).2)))
    omega

/-- **Erdős #834 `parts.i`** (Li): no `3`-uniform hypergraph that is critical for transversal
number `3` has minimum degree at least `7`. -/
theorem parts_i : type_of% @_root_.Erdos834.erdos_834.parts.i := by
  rintro ⟨n, H, hU, -, hτ2, hcrit, hdeg⟩
  have hne : H.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hτ2 ⟨∅, by simp, by simp⟩
  obtain ⟨e, he⟩ := hne
  obtain ⟨x, -⟩ := card_pos.mp (by rw [hU e he]; norm_num : 0 < e.card)
  have h6 := degree_le_six hU hτ2 hcrit x
  have h7 := hdeg x
  omega

end ErdosSwarm.Erdos834
