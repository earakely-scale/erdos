import ErdosSwarm.Erdos767Czipszer

/-!
# Erdős #767: Pósa's theorem `g 1 n = 2 n - 4` for `n ≥ 4`

FC `erdos_767.variants.posa` says that the largest number of edges of a graph on `n ≥ 4` vertices
with no cycle having a chord is `2 n - 4`.

Upper bound. Let `s` be a set of `4` vertices with at least `5` edges inside it. By the
longest-path lemma `exists_card_neighbors_le` (from the Czipszer module, `k = 1`) some `u ∈ s` has
at most two neighbours in `s`. The other three vertices span at most three edges, so they form a
triangle `x y z` and `u` is adjacent to exactly two of them, say `x` and `y`. Then `x u y z` is a
4-cycle with the chord `xy`. So `4` vertices span at most `4` edges. For `#s ≥ 5`, delete a vertex
with at most two neighbours in `s` and induct: `s` spans at most `2 #s - 4` edges.

Lower bound. `K_{2, n-2}` (vertices `0, 1` against the rest) has `2 n - 4` edges. A vertex `b ≥ 2`
on a cycle has two distinct cycle neighbours, both in `{0, 1}`, so every edge at `b` is a cycle
edge. Every edge has such an end, so no edge is a chord.
-/

namespace ErdosSwarm.Erdos767

open Finset SimpleGraph
open _root_.Erdos767

variable {V : Type*} {G : SimpleGraph V}

section upper

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Deleting `u ∈ s` removes exactly the edges from `u` into `s`. -/
theorem card_edgesIn_eq_erase {s : Finset V} {u : V} (hu : u ∈ s) :
    #(edgesIn (G := G) s) = #(edgesIn (G := G) (s.erase u)) + #{z ∈ s | G.Adj u z} := by
  have hunion : edgesIn (G := G) s =
      edgesIn (G := G) (s.erase u) ∪ ({z ∈ s | G.Adj u z}).image (fun z => s(u, z)) := by
    ext e
    simp only [edgesIn, mem_union, mem_image, mem_filter]
    constructor
    · rintro ⟨he, hes⟩
      by_cases heu : u ∈ e
      · right
        obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp heu
        exact ⟨z, ⟨hes z (Sym2.mem_mk_right u z), by simpa using he⟩, rfl⟩
      · left
        exact ⟨he, fun x hx => mem_erase.mpr ⟨fun h => heu (h ▸ hx), hes x hx⟩⟩
    · rintro (⟨he, hes⟩ | ⟨z, ⟨hz, hzu⟩, rfl⟩)
      · exact ⟨he, fun x hx => mem_of_mem_erase (hes x hx)⟩
      · refine ⟨by simpa using hzu, fun x hx => ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hu
        · exact hz
  rw [hunion, card_union_of_disjoint, card_image_of_injective _
    (fun a b h => Sym2.congr_right.mp h)]
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [edgesIn, mem_filter] at he
  obtain ⟨z, -, rfl⟩ := mem_image.mp he'
  exact (mem_erase.mp (he.2 u (Sym2.mem_mk_left u z))).1 rfl

omit [Fintype V] in
/-- The neighbours of `u` inside `s` lie in `s.erase u`. -/
theorem filter_adj_subset_erase (s : Finset V) (u : V) :
    ({z ∈ s | G.Adj u z} : Finset V) ⊆ s.erase u := by
  intro z hz
  rw [mem_filter] at hz
  exact mem_erase.mpr ⟨(G.ne_of_adj hz.2).symm, hz.1⟩

/-- At most `#s (#s - 1) / 2` edges lie inside `s`. -/
theorem two_mul_card_edgesIn_add_le (s : Finset V) :
    2 * #(edgesIn (G := G) s) + #s ≤ #s * #s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · have : edgesIn (G := G) (∅ : Finset V) = ∅ := by
        rw [edgesIn, filter_eq_empty_iff]
        intro e _ h
        induction e using Sym2.ind with
        | _ a b => exact absurd (h a (Sym2.mem_mk_left a b)) (notMem_empty a)
      rw [this, card_empty]
      simp only [card_empty] at hn
      omega
    have hE := card_edgesIn_eq_erase (G := G) hu
    have hc : #(s.erase u) = n - 1 := by rw [card_erase_of_mem hu, hn]
    have hpos : 1 ≤ n := by rw [← hn]; exact card_pos.mpr ⟨u, hu⟩
    have h1 := ih (n - 1) (by omega) (s.erase u) hc
    have hd := card_le_card (filter_adj_subset_erase (G := G) s u)
    rw [hc] at hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hpos
    simp only [Nat.add_sub_cancel] at h1 hd
    have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
    rw [hsq]
    omega

/-- In a set of three vertices spanning three edges, any two vertices are adjacent. -/
theorem adj_of_card_edgesIn_three {s : Finset V} (hs : #s = 3)
    (hE : 3 ≤ #(edgesIn (G := G) s)) {v w : V} (hv : v ∈ s) (hw : w ∈ s) (hvw : v ≠ w) :
    G.Adj v w := by
  have hE' := card_edgesIn_eq_erase (G := G) hv
  have hc : #(s.erase v) = 2 := by rw [card_erase_of_mem hv, hs]
  have hB := two_mul_card_edgesIn_add_le (G := G) (s.erase v)
  rw [hc] at hB
  have hsub := filter_adj_subset_erase (G := G) s v
  have heq : ({z ∈ s | G.Adj v z} : Finset V) = s.erase v :=
    eq_of_subset_of_card_le hsub (by omega)
  have hw' : w ∈ ({z ∈ s | G.Adj v z} : Finset V) := heq ▸ mem_erase.mpr ⟨hvw.symm, hw⟩
  exact (mem_filter.mp hw').2

end upper

/-- A 4-cycle `a b c d` with the chord `ac` is a cycle with one chord at a cycle vertex. -/
theorem hasCycleWithIncidentChords_one_of_four {a b c d : V} (hab : G.Adj a b)
    (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) (hac : G.Adj a c) (hbd : b ≠ d) :
    HasCycleWithIncidentChords G 1 := by
  have h1 := hab.ne
  have h2 := hbc.ne
  have h3 := hcd.ne
  have h4 := hda.ne
  have h5 := hac.ne
  let w : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  refine ⟨a, w, ?_, fun _ => c, fun i j _ => Subsingleton.elim i j, fun _ => ?_⟩
  · simp [w, Walk.cons_isCycle_iff, Walk.cons_isPath_iff, h1, h2, h3, h4, h5, hbd, h1.symm,
      h4.symm, h5.symm]
  · rw [Walk.isChord_sym2Mk]
    simp [w, hac, h1, h3, h5, h2.symm, h4.symm, h5.symm]

section upper

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Four vertices span at most four edges, unless `G` has a cycle with a chord. -/
theorem card_edgesIn_le_four (hG : ¬ HasCycleWithIncidentChords G 1) {s : Finset V}
    (hs : #s = 4) : #(edgesIn (G := G) s) ≤ 4 := by
  by_contra! h5
  obtain ⟨u, hu, hdeg⟩ := exists_card_neighbors_le 1 hG (s := s) (by rw [← card_pos]; omega)
  have hs'c : #(s.erase u) = 3 := by rw [card_erase_of_mem hu]; omega
  have hE := card_edgesIn_eq_erase (G := G) hu
  have hB := two_mul_card_edgesIn_add_le (G := G) (s.erase u)
  rw [hs'c] at hB
  have hd2 : #({z ∈ s | G.Adj u z} : Finset V) = 2 := by omega
  have hE3 : 3 ≤ #(edgesIn (G := G) (s.erase u)) := by omega
  obtain ⟨x, y, hxy, hN⟩ := card_eq_two.mp hd2
  have hx : x ∈ ({z ∈ s | G.Adj u z} : Finset V) := hN ▸ mem_insert_self x {y}
  have hy : y ∈ ({z ∈ s | G.Adj u z} : Finset V) := hN ▸ mem_insert_of_mem (mem_singleton_self y)
  have hxs' := filter_adj_subset_erase (G := G) s u hx
  have hys' := filter_adj_subset_erase (G := G) s u hy
  rw [mem_filter] at hx hy
  have h1 : #(((s.erase u).erase x).erase y) = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hys'⟩), card_erase_of_mem hxs', hs'c]
  obtain ⟨z, hz⟩ := card_eq_one.mp h1
  have hzmem : z ∈ ((s.erase u).erase x).erase y := hz ▸ mem_singleton_self z
  have hzs' : z ∈ s.erase u := mem_of_mem_erase (mem_of_mem_erase hzmem)
  have hzy : z ≠ y := (mem_erase.mp hzmem).1
  have hzx : z ≠ x := (mem_erase.mp (mem_of_mem_erase hzmem)).1
  have huz : u ≠ z := fun h => (mem_erase.mp hzs').1 h.symm
  have hyz := adj_of_card_edgesIn_three (G := G) hs'c hE3 hys' hzs' hzy.symm
  have hzx' := adj_of_card_edgesIn_three (G := G) hs'c hE3 hzs' hxs' hzx
  have hxy' := adj_of_card_edgesIn_three (G := G) hs'c hE3 hxs' hys' hxy
  exact hG (hasCycleWithIncidentChords_one_of_four hx.2.symm hy.2 hyz hzx' hxy' huz)

/-- Pósa: a set `s` of at least `4` vertices spans at most `2 #s - 4` edges, unless `G` has a
cycle with a chord. -/
theorem card_edgesIn_add_four_le (hG : ¬ HasCycleWithIncidentChords G 1) (n : ℕ) :
    ∀ s : Finset V, #s = n → 4 ≤ n → #(edgesIn (G := G) s) + 4 ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs
    rcases Nat.eq_or_lt_of_le hs with h4 | h5
    · have := card_edgesIn_le_four hG (hn.trans h4.symm)
      omega
    · obtain ⟨u, hu, hdeg⟩ :=
        exists_card_neighbors_le 1 hG (s := s) (by rw [← card_pos]; omega)
      have hE := card_edgesIn_eq_erase (G := G) hu
      have hc : #(s.erase u) = n - 1 := by rw [card_erase_of_mem hu, hn]
      have := ih (n - 1) (by omega) (s.erase u) hc (by omega)
      omega

end upper

/-- Pósa's upper bound: a graph on at least `4` vertices with no cycle having a chord has at most
`2 |V| - 4` edges. -/
theorem card_edgeFinset_add_four_le [Fintype V] [DecidableRel G.Adj]
    (hG : ¬ HasCycleWithIncidentChords G 1) (hV : 4 ≤ Fintype.card V) :
    #G.edgeFinset + 4 ≤ 2 * Fintype.card V := by
  classical
  have h := card_edgesIn_add_four_le hG _ (univ : Finset V) card_univ hV
  have : edgesIn (G := G) (univ : Finset V) = G.edgeFinset := by
    rw [edgesIn]
    exact filter_true_of_mem fun e _ x _ => mem_univ x
  rw [this] at h
  convert h using 3

/-- `g 1 n ≤ 2 n - 4` for `n ≥ 4`. -/
theorem posa_upper {n : ℕ} (hn : 4 ≤ n) : g 1 n ≤ 2 * n - 4 := by
  classical
  apply csSup_le'
  rintro m ⟨G, hG, rfl⟩
  have := card_edgeFinset_add_four_le hG (by rw [Fintype.card_fin]; exact hn)
  rw [Fintype.card_fin] at this
  apply Nat.le_sub_of_add_le
  convert this using 3

/-- `K_{2, n-2}` on `Fin n`: the vertices `0` and `1` against the rest. -/
def posaGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

theorem posaGraph_adj {n : ℕ} {i j : Fin n} :
    (posaGraph n).Adj i j ↔ (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val) := Iff.rfl

instance (n : ℕ) : DecidableRel (posaGraph n).Adj := fun _ _ =>
  decidable_of_iff _ posaGraph_adj.symm

/-- In `K_{2, n-2}`, an edge at a vertex `b ≥ 2` of a cycle is an edge of the cycle. -/
theorem posaGraph_mem_edges {n : ℕ} {v : Fin n} {c : (posaGraph n).Walk v v} (hc : c.IsCycle)
    {a b : Fin n} (ha : a.val < 2) (hb : 2 ≤ b.val) (hbs : b ∈ c.support) :
    s(a, b) ∈ c.edges := by
  obtain ⟨x, y, hxy, hN⟩ := Set.ncard_eq_two.mp (hc.ncard_neighborSet_toSubgraph_eq_two hbs)
  have hx : c.toSubgraph.Adj b x := by
    rw [← Subgraph.mem_neighborSet, hN]
    exact Set.mem_insert x {y}
  have hy : c.toSubgraph.Adj b y := by
    rw [← Subgraph.mem_neighborSet, hN]
    exact Set.mem_insert_of_mem x rfl
  have hx' := hx.adj_sub
  have hy' := hy.adj_sub
  rw [posaGraph_adj] at hx' hy'
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have : a.val = x.val ∨ a.val = y.val := by omega
  rcases this with h | h
  · rw [Fin.ext h, Sym2.eq_swap]
    exact Walk.adj_toSubgraph_iff_mem_edges.mp hx
  · rw [Fin.ext h, Sym2.eq_swap]
    exact Walk.adj_toSubgraph_iff_mem_edges.mp hy

/-- `K_{2, n-2}` has no cycle with a chord. -/
theorem posaGraph_not_hasCycleWithIncidentChords (n : ℕ) :
    ¬ HasCycleWithIncidentChords (posaGraph n) 1 := by
  rintro ⟨v, c, hc, f, -, hf⟩
  obtain ⟨hadj, hne, hv, hw⟩ := Walk.isChord_sym2Mk.mp (hf 0)
  rcases posaGraph_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne (posaGraph_mem_edges hc h1 h2 hw)
  · exact hne (Sym2.eq_swap ▸ posaGraph_mem_edges hc h1 h2 hv)

/-- `K_{2, n-2}` has `2 n - 4` edges. -/
theorem card_edgeFinset_posaGraph {n : ℕ} (hn : 2 ≤ n) :
    #(posaGraph n).edgeFinset = 2 * n - 4 := by
  set A : Finset (Fin n) := {i | i.val < 2} with hA
  set B : Finset (Fin n) := {i | ¬ i.val < 2} with hB
  have hAc : #A = 2 := by
    rw [hA, Fin.card_filter_val_lt]
    omega
  have hBc : #B = n - 2 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i : Fin n => i.val < 2)
    rw [card_univ, Fintype.card_fin] at this
    rw [← hA, ← hB, hAc] at this
    omega
  have hE : (posaGraph n).edgeFinset = (A ×ˢ B).image (fun p => s(p.1, p.2)) := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [mem_edgeFinset, mem_edgeSet, posaGraph_adj, mem_image, mem_product, hA, hB,
        mem_filter, mem_univ, true_and, Prod.exists, Sym2.eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨i, j, ⟨h1, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨j, i, ⟨h1, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨a, b, ⟨h1, h2⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, by omega⟩
  rw [hE, card_image_of_injOn, card_product, hAc, hBc]
  · omega
  · rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [coe_product, Set.mem_prod, mem_coe, hA, hB, mem_filter, mem_univ,
      true_and] at hab hab'
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · rfl
    · subst h1
      omega

/-- `2 n - 4 ≤ g 1 n`. -/
theorem posa_lower {n : ℕ} (hn : 2 ≤ n) : 2 * n - 4 ≤ g 1 n := by
  classical
  apply le_csSup
  · refine ⟨(1 + 1) * n, ?_⟩
    rintro m ⟨G, hG, rfl⟩
    have := card_edgeFinset_le 1 hG
    rw [Fintype.card_fin] at this
    convert this
  · refine ⟨posaGraph n, posaGraph_not_hasCycleWithIncidentChords n, ?_⟩
    rw [← card_edgeFinset_posaGraph hn]
    convert rfl

/-- Pósa: `g 1 n = 2 n - 4` for `n ≥ 4`. -/
theorem posa (n : ℕ) (hn : 4 ≤ n) : g 1 n = 2 * n - 4 :=
  le_antisymm (posa_upper hn) (posa_lower (by omega))

end ErdosSwarm.Erdos767
