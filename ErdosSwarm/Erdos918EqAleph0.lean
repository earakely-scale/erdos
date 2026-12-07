import Mathlib
import FormalConjectures.ErdosProblems.«918»

/-!
# Erdős #918: the `= ℵ₀` variants are impossible

FC `Erdos918` states the four `= ℵ₀` variants of Erdős's questions as `textbook` facts: no graph
on `ℵ₂` vertices with chromatic cardinal `ℵ₂` has chromatic cardinal exactly `ℵ₀` on every
(induced) subgraph with `ℵ₁` vertices (`parts.i`), and no graph on `ℵ_{ω+1}` vertices with
chromatic cardinal `ℵ₁` has chromatic cardinal exactly `ℵ₀` on every (induced) subgraph with
`ℵ_ω` vertices (`parts.ii`). This file proves all four.

The common point: a graph with no edges has chromatic cardinal at most `1 < ℵ₀`
(`chromaticCardinal_le_one`). So it is enough to find a vertex set of the right size that is
independent in `G`.

* All subgraphs: the subgraph with vertex set `W` and no edges (`edgelessSubgraph`).
* Induced, `parts.i`: an `ℵ₁`-set `W` has a colouring with `ℵ₀` colours. Since `ℵ₁` is regular,
  one colour class has `ℵ₁` vertices (`Cardinal.infinite_pigeonhole_card`), and it is independent.
* Induced, `parts.ii`: the pigeonhole on an `ℵ_ω`-set fails (`cof ℵ_ω = ℵ₀`). Instead colour all of
  `V` with `ℵ₁` colours. Since `ℵ_{ω+1}` is regular and `ℵ₁ < ℵ_{ω+1}`, one colour class has
  `ℵ_{ω+1}` vertices, and an `ℵ_ω`-subset of it is independent.
-/

namespace ErdosSwarm.Erdos918

open Cardinal SimpleGraph
open scoped Ordinal

universe u

/-- A graph without edges has chromatic cardinal at most `1`: colour every vertex with the
same colour. -/
theorem chromaticCardinal_le_one {V : Type u} (G : SimpleGraph V) (h : ∀ a b, ¬ G.Adj a b) :
    G.chromaticCardinal ≤ 1 := by
  refine csInf_le' ⟨PUnit.{u + 1}, mk_punit, ⟨Coloring.mk (fun _ => PUnit.unit) ?_⟩⟩
  intro v w hvw
  exact (h v w hvw).elim

/-- A graph without edges does not have chromatic cardinal `ℵ₀`. -/
theorem chromaticCardinal_ne_aleph0 {V : Type u} (G : SimpleGraph V) (h : ∀ a b, ¬ G.Adj a b) :
    G.chromaticCardinal ≠ ℵ₀ := fun he =>
  (chromaticCardinal_le_one G h).not_gt (he ▸ one_lt_aleph0)

/-- The graph induced on an independent set has chromatic cardinal different from `ℵ₀`. -/
theorem chromaticCardinal_induce_ne_aleph0 {V : Type u} (G : SimpleGraph V) {S : Set V}
    (hS : G.IsIndepSet S) : (G.induce S).chromaticCardinal ≠ ℵ₀ := by
  refine chromaticCardinal_ne_aleph0 _ fun a b hab => ?_
  have hab' : G.Adj a.1 b.1 := hab
  exact hS a.2 b.2 (G.ne_of_adj hab') hab'

/-- A nonzero chromatic cardinal is attained by a colouring. -/
theorem exists_coloring_of_chromaticCardinal_eq {V : Type u} (G : SimpleGraph V) {κ : Cardinal}
    (h : G.chromaticCardinal = κ) (hκ : κ ≠ 0) :
    ∃ C : Type u, #C = κ ∧ Nonempty (G.Coloring C) := by
  set s : Set Cardinal := {κ | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)} with hs
  have hne : s.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    have h0 : G.chromaticCardinal = 0 := by
      change sInf s = 0
      rw [he]
      exact Cardinal.sInf_empty
    exact hκ (h ▸ h0)
  obtain ⟨C, hC, hc⟩ := (show G.chromaticCardinal ∈ s from csInf_mem hne)
  exact ⟨C, hC.trans h, hc⟩

/-- Pigeonhole for colourings: if fewer than `cof θ` colours are used on at least `θ ≥ ℵ₀`
vertices, some colour class gives an independent set with exactly `θ` vertices. -/
theorem exists_isIndepSet_of_coloring {V C : Type u} {G : SimpleGraph V} (c : G.Coloring C)
    (θ : Cardinal) (hθ : θ ≤ #V) (h₁ : ℵ₀ ≤ θ) (h₂ : #C < θ.ord.cof) :
    ∃ S : Set V, G.IsIndepSet S ∧ #S = θ := by
  obtain ⟨a, ha⟩ := infinite_pigeonhole_card c θ hθ h₁ h₂
  obtain ⟨S, hSsub, hS⟩ := le_mk_iff_exists_subset.1 ha
  refine ⟨S, fun v hv w hw _ hvw => c.valid hvw ?_, hS⟩
  rw [hSsub hv, hSsub hw]

/-- An independent set of an induced subgraph is independent in the graph. -/
theorem isIndepSet_image_val {V : Type u} {G : SimpleGraph V} {W : Set V} {S : Set W}
    (hS : (G.induce W).IsIndepSet S) : G.IsIndepSet (Subtype.val '' S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
  exact hS ha hb (fun h => hab (congrArg Subtype.val h)) hadj

/-- The subgraph of `G` with vertex set `W` and no edges. -/
def edgelessSubgraph {V : Type u} (G : SimpleGraph V) (W : Set V) : G.Subgraph where
  verts := W
  Adj _ _ := False
  adj_sub h := h.elim
  edge_vert h := h.elim
  symm := ⟨fun _ _ h => h⟩

theorem edgelessSubgraph_coe_ne_aleph0 {V : Type u} (G : SimpleGraph V) (W : Set V) :
    (edgelessSubgraph G W).coe.chromaticCardinal ≠ ℵ₀ :=
  chromaticCardinal_ne_aleph0 _ fun _ _ h => h

/-- A type has a subset of every cardinality `κ ≤ #V`. -/
theorem exists_set_mk_eq {V : Type u} {κ : Cardinal} (hκ : κ ≤ #V) : ∃ W : Set V, #W = κ :=
  le_mk_iff_exists_set.1 hκ

theorem aleph_one_le_aleph_two : ℵ₁ ≤ ℵ_ 2 :=
  aleph_le_aleph.2 (by norm_num)

theorem aleph_omega_le_aleph_omega_add_one : ℵ_ ω ≤ ℵ_ (ω + 1) :=
  aleph_le_aleph.2 (Order.le_succ _)

theorem aleph_one_lt_aleph_omega_add_one : ℵ₁ < ℵ_ (ω + 1) :=
  aleph_lt_aleph.2 (Ordinal.one_lt_omega0.trans_le (Order.le_succ _))

/-- FC `erdos_918.variants.eq_aleph_0.parts.i`. -/
theorem eq_aleph_0_parts_i :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ_ 2 ∧
      ∀ (W : Set V) (_ : #W = ℵ₁), (G.induce W).chromaticCardinal = ℵ₀ := by
  rintro ⟨V, G, hV, -, hW⟩
  obtain ⟨W, hWc⟩ := exists_set_mk_eq (hV ▸ aleph_one_le_aleph_two : ℵ₁ ≤ #V)
  obtain ⟨C, hC, ⟨c⟩⟩ := exists_coloring_of_chromaticCardinal_eq _ (hW W hWc) aleph0_ne_zero
  obtain ⟨S, hS, hSc⟩ := exists_isIndepSet_of_coloring c ℵ₁ hWc.ge (aleph0_le_aleph 1)
    (by rw [isRegular_aleph_one.cof_ord, hC]; exact aleph0_lt_aleph_one)
  refine chromaticCardinal_induce_ne_aleph0 G (isIndepSet_image_val hS) (hW _ ?_)
  rw [mk_image_eq Subtype.val_injective, hSc]

/-- FC `erdos_918.variants.eq_aleph_0.parts.ii`. -/
theorem eq_aleph_0_parts_ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (W : Set V) (_ : #W = ℵ_ ω), (G.induce W).chromaticCardinal = ℵ₀ := by
  rintro ⟨V, G, hV, hχ, hW⟩
  obtain ⟨C, hC, ⟨c⟩⟩ :=
    exists_coloring_of_chromaticCardinal_eq G hχ (aleph_pos 1).ne'
  obtain ⟨S, hS, hSc⟩ := exists_isIndepSet_of_coloring c (ℵ_ (ω + 1)) hV.ge (aleph0_le_aleph _)
    (by rw [(isRegular_aleph_add_one ω).cof_ord, hC]; exact aleph_one_lt_aleph_omega_add_one)
  obtain ⟨T, hTS, hTc⟩ :=
    le_mk_iff_exists_subset.1 (hSc ▸ aleph_omega_le_aleph_omega_add_one : ℵ_ ω ≤ #S)
  exact chromaticCardinal_induce_ne_aleph0 G (hS.mono hTS) (hW T hTc)

/-- FC `erdos_918.variants.eq_aleph_0_all_subgraphs.parts.i`. -/
theorem eq_aleph_0_all_subgraphs_parts_i :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ 2 ∧ G.chromaticCardinal = ℵ_ 2 ∧
      ∀ (H : G.Subgraph) (_ : #H.verts = ℵ₁), H.coe.chromaticCardinal = ℵ₀ := by
  rintro ⟨V, G, hV, -, hH⟩
  obtain ⟨W, hWc⟩ := exists_set_mk_eq (hV ▸ aleph_one_le_aleph_two : ℵ₁ ≤ #V)
  exact edgelessSubgraph_coe_ne_aleph0 G W (hH (edgelessSubgraph G W) hWc)

/-- FC `erdos_918.variants.eq_aleph_0_all_subgraphs.parts.ii`. -/
theorem eq_aleph_0_all_subgraphs_parts_ii :
    ¬∃ (V : Type u) (G : SimpleGraph V), #V = ℵ_ (ω + 1) ∧ G.chromaticCardinal = ℵ₁ ∧
      ∀ (H : G.Subgraph) (_ : #H.verts = ℵ_ ω), H.coe.chromaticCardinal = ℵ₀ := by
  rintro ⟨V, G, hV, -, hH⟩
  obtain ⟨W, hWc⟩ := exists_set_mk_eq (hV ▸ aleph_omega_le_aleph_omega_add_one : ℵ_ ω ≤ #V)
  exact edgelessSubgraph_coe_ne_aleph0 G W (hH (edgelessSubgraph G W) hWc)

end ErdosSwarm.Erdos918
