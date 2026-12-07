import FormalConjectures.ErdosProblems.«944»

/-!
# A degree bound for `IsErdos944 (m + 1) r` graphs (Erdős #944)

Lean-checked (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`).

Let `G` be `IsErdos944 (m + 1) r`: it is `(m + 1)`-critical and every set of edges whose deletion
lowers the chromatic number has more than `r` elements.

* `le_card_neighbor_color_of_isErdos944`: for any vertex `v`, any `m`-colouring `c` of `G − v` and
  any colour `i`, at least `r + 1` neighbours `w` of `v` have `c w = i`. Colour `v` with `i`: the
  only monochromatic edges are the `v w` with `c w = i`, so deleting them leaves an `m`-colourable
  graph. That edge set is critical and so has more than `r` elements.
* `mul_succ_le_degree_of_isErdos944`: `m * (r + 1) ≤ G.degree v`. `G − v` is `m`-colourable
  because `v` is critical, and distinct colours meet disjoint sets of neighbours.
* `isErdos944_iff_monochromatic`: for a finite `(m + 1)`-critical `G`, `G.IsErdos944 (m + 1) r`
  holds exactly when every map `c : V → Fin m` has more than `r` monochromatic edges. Indeed
  `G.deleteEdges E` is `m`-coloured by `c` exactly when `E` contains every `c`-monochromatic edge.

The degree bound is exact for the accepted witnesses: Kitamura's graph `K4.graph` (`k = 4`, `r = 1`)
is 6-regular and `G17 = C₁₇(1, 3, 4, 5)` (`k = 5`, `r = 1`) is 8-regular
(`experiments/erdos944/degree/CheckDegree.lean`).
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u

/-- An `m`-colouring of `G − v` extends to an `m`-colouring of `G` minus the edges from `v` to the
colour class `i`: give `v` the colour `i`. -/
private theorem colorable_deleteEdges_star {V : Type u} (G : SimpleGraph V) {m : ℕ} (v : V)
    (c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin m)) (i : Fin m) :
    (G.deleteEdges ((fun w : ({v}ᶜ : Set V) => s(v, w.1)) ''
      {w : ({v}ᶜ : Set V) | G.Adj v w ∧ c w = i})).Colorable m := by
  classical
  refine ⟨Coloring.mk (fun x => if hx : x = v then i else c ⟨x, hx⟩) ?_⟩
  intro x y hxy
  rw [deleteEdges_adj] at hxy
  obtain ⟨hxy, hnot⟩ := hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst hx; subst hy; exact (G.irrefl hxy).elim
  · subst hx
    simp only [dite_true, hy, dite_false]
    intro heq
    exact hnot ⟨⟨y, hy⟩, ⟨hxy, heq.symm⟩, rfl⟩
  · subst hy
    simp only [dite_true, hx, dite_false]
    intro heq
    exact hnot ⟨⟨x, hx⟩, ⟨hxy.symm, heq⟩, Sym2.eq_swap⟩
  · simp only [hx, hy, dite_false]
    exact c.valid (by simpa using hxy)

/-- In an `IsErdos944 (m + 1) r` graph, for every vertex `v`, every `m`-colouring of `G − v` and
every colour `i`, at least `r + 1` neighbours of `v` get the colour `i`. Lean-checked. -/
theorem le_card_neighbor_color_of_isErdos944 {V : Type u} [Fintype V] (G : SimpleGraph V)
    {m r : ℕ} (h : G.IsErdos944 (m + 1) r) (v : V)
    (c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin m)) (i : Fin m) :
    r + 1 ≤ {w : ({v}ᶜ : Set V) | G.Adj v w ∧ c w = i}.ncard := by
  have hinj : Function.Injective (fun w : ({v}ᶜ : Set V) => s(v, w.1)) := by
    intro a b hab
    exact Subtype.ext (Sym2.congr_right.mp hab)
  have hcrit := h.2 _ (by
    show _ < G.chromaticNumber
    rw [h.1.1]
    calc _ ≤ (m : ℕ∞) := (colorable_deleteEdges_star G v c i).chromaticNumber_le
      _ < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m)
  rw [Set.ncard_image_of_injective _ hinj] at hcrit
  exact hcrit

/-- The FC vertex deletion of `v` receives a homomorphism from `G.induce {v}ᶜ`. -/
private def induceDeleteVertsHom {V : Type u} (G : SimpleGraph V) (v : V) :
    G.induce ({v}ᶜ : Set V) →g ((⊤ : G.Subgraph).deleteVerts {v}).coe where
  toFun w := ⟨w.1, ⟨Set.mem_univ _, w.2⟩⟩
  map_rel' {a b} hab := by
    simp only [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj, Subgraph.verts_top,
      Set.mem_univ, Set.mem_singleton_iff, true_and]
    exact ⟨a.2, b.2, by simpa using hab⟩

/-- In an `(m + 1)`-critical graph, `G − v` is `m`-colourable. -/
theorem colorable_induce_compl_of_isCritical {V : Type u} (G : SimpleGraph V) {m : ℕ}
    (hG : G.IsCritical (m + 1)) (v : V) : (G.induce ({v}ᶜ : Set V)).Colorable m := by
  have hv := hG.2 v
  change ((⊤ : G.Subgraph).deleteVerts {v}).coe.chromaticNumber <
    (⊤ : G.Subgraph).coe.chromaticNumber at hv
  rw [chromaticNumber_congr Subgraph.topIso, hG.1] at hv
  have hcol : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Colorable m := by
    by_contra hnc
    rw [← lt_chromaticNumber_iff_not_colorable] at hnc
    exact absurd hv (not_lt.mpr (Order.add_one_le_of_lt hnc))
  exact hcol.of_hom (induceDeleteVertsHom G v)

/-- **Degree bound.** Every vertex of an `IsErdos944 (m + 1) r` graph has degree at least
`m * (r + 1)`. Lean-checked. -/
theorem mul_succ_le_degree_of_isErdos944 {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m r : ℕ} (h : G.IsErdos944 (m + 1) r) (v : V) :
    m * (r + 1) ≤ G.degree v := by
  classical
  obtain ⟨c⟩ := colorable_induce_compl_of_isCritical G h.1 v
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let f : V → Fin m := fun w => if hw : w = v then ⟨0, hm⟩ else c ⟨w, hw⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (s := G.neighborFinset v) (t := Finset.univ)
    (f := f) (fun _ _ => Finset.mem_univ _)
  have hfib : ∀ i : Fin m, r + 1 ≤ ((G.neighborFinset v).filter (fun w => f w = i)).card := by
    intro i
    refine (le_card_neighbor_color_of_isErdos944 G h v c i).trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, mem_neighborFinset,
      Subtype.exists, Set.mem_compl_iff, Set.mem_singleton_iff, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨hw, hadj, hc⟩
      exact ⟨hadj, by simp [f, hw, hc]⟩
    · rintro ⟨hadj, hc⟩
      have hw : w ≠ v := (G.ne_of_adj hadj).symm
      exact ⟨hw, hadj, by simpa [f, hw] using hc⟩
  rw [← card_neighborFinset_eq_degree, hsum]
  calc m * (r + 1) = ∑ _i : Fin m, (r + 1) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hfib i)

/-- **Monochromatic-edge criterion.** A finite `(m + 1)`-critical graph is `IsErdos944 (m + 1) r`
exactly when every map `V → Fin m` has more than `r` monochromatic edges. Lean-checked. -/
theorem isErdos944_iff_monochromatic {V : Type u} [Finite V] (G : SimpleGraph V) {m r : ℕ}
    (hG : G.IsCritical (m + 1)) :
    G.IsErdos944 (m + 1) r ↔
      ∀ c : V → Fin m, r < {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ x ∈ e, ∀ y ∈ e, c x = c y}.ncard := by
  constructor
  · intro h c
    apply h.2
    show _ < G.chromaticNumber
    rw [hG.1]
    have hcol : (G.deleteEdges
        {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ x ∈ e, ∀ y ∈ e, c x = c y}).Colorable m := by
      refine ⟨Coloring.mk c ?_⟩
      intro x y hxy heq
      rw [deleteEdges_adj] at hxy
      refine hxy.2 ⟨hxy.1, ?_⟩
      intro a ha b hb
      rw [Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [heq]
    calc _ ≤ (m : ℕ∞) := hcol.chromaticNumber_le
      _ < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
  · intro h
    refine ⟨hG, fun edges hcrit => ?_⟩
    have hlt : (G.deleteEdges edges).chromaticNumber < ((m + 1 : ℕ) : ℕ∞) := hG.1 ▸ hcrit
    have hcol : (G.deleteEdges edges).Colorable m := by
      by_contra hnc
      rw [← lt_chromaticNumber_iff_not_colorable] at hnc
      exact absurd hlt (not_lt.mpr (Order.add_one_le_of_lt hnc))
    obtain ⟨c⟩ := hcol
    refine (h c).trans_le (Set.ncard_le_ncard ?_ (Set.toFinite edges))
    rintro e ⟨he, hmono⟩
    induction e using Sym2.ind with
    | h x y =>
      by_contra hne
      have hadj : (G.deleteEdges edges).Adj x y := by
        rw [deleteEdges_adj]
        exact ⟨he, hne⟩
      exact c.valid hadj (hmono x (Sym2.mem_mk_left x y) y (Sym2.mem_mk_right x y))

end ErdosSwarm.Erdos944
