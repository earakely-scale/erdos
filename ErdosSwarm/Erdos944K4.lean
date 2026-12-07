import ErdosSwarm.Erdos944Basic
import ErdosSwarm.Erdos944Criterion
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Kitamura's four-chromatic graph for Erdős #944

The vertices are the elements of `S₄ × C₂`. Right multiplication by any of six
involutions gives an edge. Left translation reduces vertex deletion to the
identity and edge deletion to one edge for each generator.

We check a three-coloring of the punctured graph, then search all three colors
on the six edge-deleted graphs. Each search keeps one bit mask per color,
recording the vertices forbidden that color by previously colored neighbors.

The graph is due to Kenta Kitamura.
[Source at revision 9606d77](https://github.com/KitaKen1/erdos-944-dirac-k4-lean/tree/9606d77fa8418bbcf30ab5807299ba588674a78a).
-/

universe u

namespace ErdosSwarm.Erdos944

open SimpleGraph

namespace K4

/-- The permutation and the bit of a vertex in Kitamura's graph. -/
abbrev Vertex := Equiv.Perm (Fin 4) × Multiplicative (Fin 2)

/-- The six involutions, in order of the lexicographic labels of the identity's neighbors. -/
def generator : Fin 6 → Vertex := ![
  (Equiv.swap 2 3, 1), (Equiv.swap 1 2, 1), (Equiv.swap 0 1 * Equiv.swap 2 3, 1),
  (Equiv.swap 0 2, 1), (1, Multiplicative.ofAdd 1),
  (Equiv.swap 0 2 * Equiv.swap 1 3, Multiplicative.ofAdd 1)]

/-- The right Cayley graph of the six generators, in any universe. -/
def graph : SimpleGraph (ULift.{u} Vertex) :=
  (mulCayley (Set.range generator)).comap ULift.down

private theorem generator_sq : ∀ k, generator k * generator k = 1 := by decide +kernel

private theorem generator_ne_one : ∀ k, generator k ≠ 1 := by decide +kernel

theorem graph_adj_iff {x y : ULift.{u} Vertex} :
    graph.Adj x y ↔ ∃ k, x.down * generator k = y.down := by
  change (mulCayley _).Adj x.down y.down ↔ _
  rw [mulCayley_adj']
  constructor
  · rintro ⟨_, _, ⟨k, rfl⟩, h | h⟩
    · exact ⟨k, h⟩
    · exact ⟨k, by rw [h, mul_assoc, generator_sq, mul_one]⟩
  · rintro ⟨k, h⟩
    refine ⟨?_, _, ⟨k, rfl⟩, Or.inl h⟩
    intro he
    exact generator_ne_one k (mul_left_cancel (a := x.down) (by simpa [← he] using h))

-- Use the direct finite enumeration of permutations for the two kernel checks on the group.
local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

/-- Lexicographic permutation rank, with an offset of 24 in the second layer. -/
def label (x : Vertex) : Fin 48 :=
  let p := x.1
  Fin.ofNat 48 (24 * x.2.toAdd.val + 6 * (p 0).val +
    2 * ((if p 2 < p 1 then 1 else 0) + (if p 3 < p 1 then 1 else 0)) +
    (if p 3 < p 2 then 1 else 0))

-- Decode the three factorial digits by moving the chosen element to the front of each suffix.
private def vertexAt (i : Fin 48) : Vertex :=
  let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let c : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let first := (![1, a, b * a, c * b * a] : Fin 4 → Equiv.Perm (Fin 4))
    (Fin.ofNat 4 (i.val / 6))
  let second := (![1, b, c * b] : Fin 3 → Equiv.Perm (Fin 4)) (Fin.ofNat 3 (i.val / 2))
  (first * second * (if i.val % 2 = 0 then 1 else c),
    Multiplicative.ofAdd (Fin.ofNat 2 (i.val / 24)))

private theorem vertexAt_label : ∀ x, vertexAt (label x) = x := by decide +kernel

-- The entry at 0 is unused in the punctured graph.
private def punctureColor (x : Vertex) : Fin 3 :=
  (#v[
    0, 2, 2, 0, 0, 1, 1, 0, 0, 2, 2, 0, 2, 0, 1, 2, 2, 1, 2, 1, 1, 0, 2, 1,
    0, 1, 1, 2, 2, 0, 0, 2, 2, 0, 0, 1, 1, 2, 2, 0, 1, 2, 1, 0, 2, 1, 1, 2
  ] : Vector (Fin 3) 48).get (label x)

private theorem puncture_valid : ∀ (x : Vertex) (k : Fin 6), x ≠ 1 → x * generator k ≠ 1 →
    punctureColor x ≠ punctureColor (x * generator k) := by decide +kernel

/-- Left translation of the punctured coloring gives three colors after any vertex deletion. -/
theorem delete_vertex_colorable (v : ULift.{u} Vertex) : (graph.induce {v}ᶜ).Colorable 3 := by
  refine ⟨Coloring.mk (fun w => punctureColor (v.down⁻¹ * w.1.down)) ?_⟩
  intro x y hxy
  obtain ⟨k, hk⟩ := graph_adj_iff.mp (show graph.Adj x.1 y.1 from hxy)
  have keep (w : ({v}ᶜ : Set (ULift.{u} Vertex))) : v.down⁻¹ * w.1.down ≠ 1 := by
    intro h
    exact w.2 (ULift.down_injective (inv_mul_eq_one.mp h).symm)
  have hstep : v.down⁻¹ * x.1.down * generator k = v.down⁻¹ * y.1.down := by rw [mul_assoc, hk]
  simpa only [hstep] using puncture_valid _ k (keep x) (hstep ▸ keep y)

/- Excluding three colors after an edge deletion. -/

/-- Turn a list of vertex labels into a mask of their bit positions. -/
private def mask : List (Fin 48) → ℕ
  | [] => 0
  | v :: vs => 2 ^ v.val ||| mask vs

private theorem mask_spec (vs : List (Fin 48)) (w : Fin 48) :
    (mask vs).testBit w = true ↔ w ∈ vs := by
  induction vs with
  | nil => simp [mask]
  | cons v vs ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons, Fin.val_inj]
    exact or_congr eq_comm Iff.rfl

-- The row for v in the Cayley graph after removing the unordered pair {1, generator d}.
private def neighbors (d : Fin 6) (v : Fin 48) : List (Fin 48) :=
  let x := vertexAt v
  ((List.finRange 6).filter fun k => s(x, x * generator k) ≠ s(1, generator d)).map
    fun k => label (x * generator k)

-- Vertices 43 and 46 are adjacent in every representative. Give them colors 0 and 1.
private theorem first_edge : ∀ d, 46 ∈ neighbors d 43 := by decide +kernel

-- Visit the remaining vertices in a fixed order that exposes conflicts early.
private def visitOrder : List (Fin 48) := [
  22, 19, 28, 4, 1, 25, 8, 32, 30, 6, 15, 17, 41, 39,
  33, 18, 38, 5, 9, 14, 42, 29, 12, 35, 3, 44, 27, 20, 11, 36,
  34, 2, 13, 45, 37, 26, 21, 10, 47, 40, 0, 7, 16, 24, 31, 23]

private def rows (d : Fin 6) : List (Fin 48 × ℕ) :=
  visitOrder.map fun v => (v, mask (neighbors d v))

private def searchThree : List (Fin 48 × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | (v, ns) :: rest, a, b, c =>
    (!a.testBit v && searchThree rest (a ||| ns) b c) ||
    (!b.testBit v && searchThree rest a (b ||| ns) c) ||
    (!c.testBit v && searchThree rest a b (c ||| ns))

-- A mask is valid for a color if every vertex it forbids really has a different color.
private def validMask (f : Fin 48 → Fin 3) (m : ℕ) (color : Fin 3) : Prop :=
  ∀ v : Fin 48, m.testBit v = true → f v ≠ color

private theorem searchThree_of_coloring (f : Fin 48 → Fin 3) (rs : List (Fin 48 × ℕ))
    (a b c : ℕ) (ha : validMask f a 0) (hb : validMask f b 1) (hc : validMask f c 2)
    (proper : ∀ p ∈ rs, ∀ w : Fin 48, p.2.testBit w = true → f p.1 ≠ f w) :
    searchThree rs a b c = true := by
  induction rs generalizing a b c with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨v, ns⟩ := p
    have edge := proper (v, ns) List.mem_cons_self
    have tail := fun p hp => proper p (List.mem_cons_of_mem _ hp)
    have extend (m : ℕ) (t : Fin 3) (hm : validMask f m t) (hvt : f v = t) :
        validMask f (m ||| ns) t := by
      intro w hw
      rw [Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with h | h
      · exact hm w h
      · simpa only [← hvt] using (edge w h).symm
    have free (m : ℕ) (t : Fin 3) (hm : validMask f m t) (hvt : f v = t) :
        m.testBit v = false := by
      exact Bool.eq_false_iff.mpr fun h => hm v h hvt
    simp only [searchThree, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    rcases (show f v = 0 ∨ f v = 1 ∨ f v = 2 by omega) with h | h | h
    · exact Or.inl (Or.inl ⟨free _ _ ha h, ih _ _ _ (extend _ _ ha h) hb hc tail⟩)
    · exact Or.inl (Or.inr ⟨free _ _ hb h, ih _ _ _ ha (extend _ _ hb h) hc tail⟩)
    · exact Or.inr ⟨free _ _ hc h, ih _ _ _ ha hb (extend _ _ hc h) tail⟩

private theorem search_fails : ∀ d : Fin 6,
    searchThree (rows d) (mask (neighbors d 43)) (mask (neighbors d 46)) 0 = false := by
  decide +kernel

private theorem translated_adj (x : Vertex) (d : Fin 6) {v w : Fin 48}
    (hw : w ∈ neighbors d v) :
    (graph.{u}.deleteEdges {s(ULift.up x, ULift.up (x * generator d))}).Adj
      (.up (x * vertexAt v)) (.up (x * vertexAt w)) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  have hkeep := (List.mem_filter.mp hk).2
  simp only [decide_eq_true_eq] at hkeep
  rw [vertexAt_label, deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨graph_adj_iff.mpr ⟨k, mul_assoc ..⟩, fun he => hkeep ?_⟩
  simpa [Sym2.map_mk] using congrArg (Sym2.map fun z : ULift.{u} Vertex => x⁻¹ * z.down) he

private theorem not_colorable_delete_generator (x : Vertex) (d : Fin 6) :
    ¬ (graph.{u}.deleteEdges {s(.up x, .up (x * generator d))}).Colorable 3 := by
  rintro ⟨C⟩
  let f (v : Fin 48) := C (.up (x * vertexAt v))
  have proper (v w : Fin 48) (hw : w ∈ neighbors d v) : f v ≠ f w := C.valid (translated_adj x d hw)
  have hsep := proper 43 46 (first_edge d)
  have hinj : Function.Injective (![f 43, f 46] : Fin 2 → Fin 3) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hsep he).elim | exact (hsep he.symm).elim
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair _ Fin.castSucc hinj (Fin.castSucc_injective 2)
  let g (v : Fin 48) := π (f v)
  have seed (v : Fin 48) : validMask g (mask (neighbors d v)) (g v) := by
    intro w hw
    exact fun he => proper v w ((mask_spec _ _).mp hw) (π.injective he.symm)
  have h₀ : g 43 = 0 := hπ 0
  have h₁ : g 46 = 1 := hπ 1
  have found := searchThree_of_coloring g (rows d) _ _ 0 (h₀ ▸ seed 43) (h₁ ▸ seed 46)
    (by simp [validMask])
    (by
      intro p hp w hw
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
      exact fun he => proper v w ((mask_spec (neighbors d v) w).mp hw) (π.injective he))
  rw [search_fails] at found
  contradiction

/-- The full graph has no three-coloring. -/
theorem not_three_colorable : ¬ graph.{u}.Colorable 3 := fun h =>
  not_colorable_delete_generator 1 0 (h.mono_left (graph.deleteEdges_le _))

/-- Every single-edge deletion still excludes three colors. -/
theorem delete_edge_not_three_colorable (e : Sym2 (ULift.{u} Vertex)) :
    ¬ (graph.deleteEdges {e}).Colorable 3 := by
  induction e using Sym2.ind with
  | h x y =>
    by_cases h : graph.Adj x y
    · obtain ⟨d, hd⟩ := graph_adj_iff.mp h
      simpa only [hd] using not_colorable_delete_generator.{u} x.down d
    · have he : graph.deleteEdges {s(x,y)} = graph := by
        rwa [deleteEdges_eq_self, Set.disjoint_singleton_right, mem_edgeSet]
      rw [he]
      exact not_three_colorable

/-- The 48-vertex Cayley graph has chromatic number four. -/
theorem chromatic_number : graph.{u}.chromaticNumber = 4 := by
  apply (chromaticNumber_eq_iff_colorable_not_colorable (n := 3)).2
  exact ⟨colorable_succ_of_induce_compl graph (.up 1) (delete_vertex_colorable _),
    not_three_colorable⟩

/-- Every vertex is critical. -/
theorem isCritical : graph.{u}.IsCritical 4 := by
  refine ⟨chromatic_number, fun v => ?_⟩
  show ((⊤ : graph.{u}.Subgraph).deleteVerts {v}).coe.chromaticNumber <
    (⊤ : graph.{u}.Subgraph).coe.chromaticNumber
  rw [chromaticNumber_congr Subgraph.topIso, chromatic_number]
  exact lt_of_le_of_lt ((delete_vertex_colorable v).of_hom
    (deleteVertsHom graph v)).chromaticNumber_le (by norm_num)

/-- No singleton is a critical set of edges. -/
theorem no_critical_edge (e : Sym2 (ULift.{u} Vertex)) : ¬ graph.IsCriticalEdge e := by
  change ¬ (graph.deleteEdges {e}).chromaticNumber < graph.chromaticNumber
  rw [chromatic_number, not_lt]
  exact (le_chromaticNumber_iff_not_colorable (n := 4) (by decide)).2
    (delete_edge_not_three_colorable e)

end K4

/-- Kitamura's four-chromatic case of Dirac's conjecture, at the exact FC type. -/
theorem dirac_four : type_of% @_root_.Erdos944.erdos_944.variants.dirac_conjecture.k_eq_four.{u} :=
  ⟨ULift.{u} K4.Vertex, K4.graph, (isErdos944_one_iff _ _).2 ⟨K4.isCritical, K4.no_critical_edge⟩⟩

end ErdosSwarm.Erdos944
