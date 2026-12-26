import ErdosSwarm.Erdos530CliqueSum
import ErdosSwarm.Erdos530HPerfectPieces
import ErdosSwarm.Erdos530SinglePair

/-!
# Erdős #530 P9cz: one-pair graphs are h-perfect

This assembles the h-perfection theorem of
`experiments/erdos530/upper-marginal-sharp/terminal/SINGLE_PAIR.md` and its componentwise form.

**Lean-checked here:**

* `hPerfect_induce`: if every edge of a graph on `ℤ` has length `d > 0` or sum `s`, its induced
  subgraph on any finite set of sites is h-perfect.
* `hPerfect_of_pair`: the same for a finite graph placed injectively in `ℤ`.
* `hPerfect_of_components`: a finite graph with h-perfect components is h-perfect.
* `hPerfect_of_component_pairs`: a finite graph in which each component has its own pair `(d, s)`
  is h-perfect.

**Route.** Without a rung the graph is 2-colourable (`colorable_of_no_rung`). Otherwise split it at
the least rung. The outer piece is 2-colourable and the inner piece is 2-colourable or an odd cycle,
so both are h-perfect by `Erdos530HPerfectPieces`. They meet inside the rung, which is a clique, and
`HPerfect.of_clique_cover` glues them. Missing sites do no harm: heredity passes from the whole
inner piece to the sites present. Components are glued one at a time along the empty clique.

**Not Lean-checked:** the edge-origin lemma (T5), which says that edges of a terminal graph with one
recorded pair have this form; the uniqueness of the induced odd cycle; the all-rules consequence.
No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530SinglePairHPerfect

open SimpleGraph Erdos530HPerfect Erdos530SinglePair

/-- A finite 2-colourable graph is h-perfect. -/
lemma hPerfect_of_colorable_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : G.Colorable 2) : HPerfect G :=
  hPerfect_of_coloring_bool (h.toColoring (by simp))

/-- The inner piece has finitely many sites. -/
lemma finite_inner (c d : ℤ) (j : ℕ) : (inner c d j).Finite := by
  refine ((Set.finite_Icc (-(j : ℤ)) j).image fun i => c + i * d).subset ?_
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, abs_le.mp hi, rfl⟩

/-- **One-pair graphs are h-perfect.** If every edge has length `d` or sum `s`, every finite
induced subgraph is h-perfect. -/
theorem hPerfect_induce {d s : ℤ} (hd : 0 < d) {G : SimpleGraph ℤ} (hG : Supported d s G)
    (U : Set ℤ) [Finite U] : HPerfect (G.induce U) := by
  classical
  by_cases h : ∀ c : ℤ, 2 * c = s → ∀ i : ℕ, 1 ≤ i → ¬ G.Adj (c - i * d) (c + i * d)
  · exact hPerfect_of_colorable_two
      ((colorable_of_no_rung hd hG h).of_hom (Embedding.induce U).toHom)
  push Not at h
  obtain ⟨c, hc, hex⟩ := h
  -- the least rung
  obtain ⟨hj, hr⟩ := Nat.find_spec hex
  have hmin : ∀ i : ℕ, 1 ≤ i → i < Nat.find hex → ¬ G.Adj (c - i * d) (c + i * d) :=
    fun i h1 h2 e => Nat.find_min hex h2 ⟨h1, e⟩
  generalize Nat.find hex = j at hj hr hmin
  have hin : HPerfect (G.induce (inner c d j)) := by
    have := (finite_inner c d j).to_subtype
    rcases inner_cases hd hG hc hj hr hmin with h | h
    · exact hPerfect_of_colorable_two h
    · exact h.elim fun e => (hPerfect_cycleGraph (2 * j + 1)).of_embedding e.toRelEmbedding
  let A : Set U := {x | (x : ℤ) ∈ inner c d j}
  let B : Set U := {x | (x : ℤ) ∈ outer c d j}
  refine HPerfect.of_clique_cover (A := A) (B := B) ?_ ?_ ?_ ?_ ?_
  · refine Set.eq_univ_of_forall fun x => ?_
    have : (x : ℤ) ∈ inner c d j ∪ outer c d j := by
      rw [inner_union_outer]; exact Set.mem_univ _
    exact this
  · -- the common sites are ends of the rung
    have ends : ∀ x ∈ A ∩ B, (x : ℤ) = c - j * d ∨ (x : ℤ) = c + j * d := by
      intro x hx
      have : (x : ℤ) ∈ inner c d j ∩ outer c d j := hx
      rw [inner_inter_outer hd hj] at this
      exact this
    intro x hx y hy hne
    have hne' : (x : ℤ) ≠ y := fun e => hne (Subtype.ext e)
    change G.Adj x y
    rcases ends x hx with h1 | h1 <;> rcases ends y hy with h2 | h2
    · exact absurd (h1.trans h2.symm) hne'
    · rw [h1, h2]; exact hr
    · rw [h1, h2]; exact hr.symm
    · exact absurd (h1.trans h2.symm) hne'
  · exact fun x hx y hy => no_cross hd hG hc hx hy
  · let f : (G.induce U).induce A ↪g G.induce (inner c d j) :=
      { toFun := fun x => ⟨x.1, x.2⟩
        inj' := fun a b hab => Subtype.ext (Subtype.ext (Subtype.ext_iff.mp hab :))
        map_rel_iff' := Iff.rfl }
    exact hin.of_embedding f
  · let f : (G.induce U).induce B →g G.induce (outer c d j) :=
      { toFun := fun x => ⟨x.1, x.2⟩
        map_rel' := fun h => h }
    exact hPerfect_of_colorable_two ((colorable_outer hd hG hc hj).of_hom f)

/-- A finite graph placed injectively in `ℤ`, with every edge of length `d` or sum `s`, is
h-perfect. -/
theorem hPerfect_of_pair {V : Type*} [Finite V] {d s : ℤ} (hd : 0 < d) (G : SimpleGraph V)
    (f : V ↪ ℤ) (h : ∀ ⦃x y⦄, G.Adj x y → |f x - f y| = d ∨ f x + f y = s) : HPerfect G := by
  have hG : Supported d s (G.map f) := by
    rintro _ _ ⟨-, x, y, hxy, rfl, rfl⟩; exact h hxy
  let e : G ↪g (G.map f).induce (Set.range f) :=
    { toFun := fun v => ⟨f v, v, rfl⟩
      inj' := fun a b hab => f.injective (congrArg Subtype.val hab)
      map_rel_iff' := by intro a b; exact SimpleGraph.map_adj_apply }
  exact (hPerfect_induce hd hG (Set.range f)).of_embedding e

/-- **Disjoint unions.** A finite graph whose components are h-perfect is h-perfect. -/
theorem hPerfect_of_components {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ∀ C : G.ConnectedComponent, HPerfect (G.induce C.supp)) : HPerfect G := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  -- add the components one at a time
  have key : ∀ F : Finset G.ConnectedComponent,
      HPerfect (G.induce {v | G.connectedComponentMk v ∈ F}) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact hPerfect_of_coloring_bool
        (Coloring.mk (fun _ => true) fun {x _} _ => absurd x.2 (Finset.notMem_empty _))
    | insert C F hC ih =>
      let X : Set V := {v | G.connectedComponentMk v ∈ insert C F}
      let A : Set X := {x | G.connectedComponentMk x.1 = C}
      let B : Set X := {x | G.connectedComponentMk x.1 ∈ F}
      refine HPerfect.of_clique_cover (A := A) (B := B) ?_ ?_ ?_ ?_ ?_
      · exact Set.eq_univ_of_forall fun x => Finset.mem_insert.mp x.2
      · rintro x ⟨h1, h2⟩
        exact absurd (show C ∈ F from (show _ = C from h1) ▸ h2) hC
      · rintro x ⟨h1, -⟩ y ⟨h2, -⟩ e
        have e' : G.Adj x.1 y.1 := e
        have h3 : G.connectedComponentMk x.1 = G.connectedComponentMk y.1 :=
          ConnectedComponent.sound e'.reachable
        exact hC (show C ∈ F from (h3.symm.trans h1) ▸ h2)
      · let f : (G.induce X).induce A ↪g G.induce C.supp :=
          { toFun := fun x => ⟨x.1, x.2⟩
            inj' := fun a b hab => Subtype.ext (Subtype.ext (Subtype.ext_iff.mp hab :))
            map_rel_iff' := Iff.rfl }
        exact (h C).of_embedding f
      · let f : (G.induce X).induce B ↪g G.induce {v | G.connectedComponentMk v ∈ F} :=
          { toFun := fun x => ⟨x.1, x.2⟩
            inj' := fun a b hab => Subtype.ext (Subtype.ext (Subtype.ext_iff.mp hab :))
            map_rel_iff' := Iff.rfl }
        exact ih.of_embedding f
  let e : G ↪g G.induce {v | G.connectedComponentMk v ∈ (Finset.univ : Finset _)} :=
    { toFun := fun v => ⟨v, Finset.mem_univ _⟩
      inj' := fun a b hab => congrArg Subtype.val hab
      map_rel_iff' := Iff.rfl }
  exact (key Finset.univ).of_embedding e

/-- **The componentwise bound.** A finite graph placed injectively in `ℤ` is h-perfect if each
component has its own pair `(d, s)` such that its edges have length `d` or sum `s`. -/
theorem hPerfect_of_component_pairs {V : Type*} [Finite V] (G : SimpleGraph V) (f : V ↪ ℤ)
    (h : ∀ C : G.ConnectedComponent, ∃ d s : ℤ, 0 < d ∧
      ∀ ⦃x y⦄, x ∈ C.supp → G.Adj x y → |f x - f y| = d ∨ f x + f y = s) : HPerfect G := by
  refine hPerfect_of_components fun C => ?_
  obtain ⟨d, s, hd, hC⟩ := h C
  exact hPerfect_of_pair hd _ ((Function.Embedding.subtype _).trans f) fun x y e => hC x.2 e

/-- The pentagon `1, 3, 5, 7, 9` of SINGLE_PAIR.md is h-perfect. -/
example : HPerfect (pentagon.induce (Set.Icc 1 9)) := by
  refine hPerfect_induce (d := 2) (s := 10) (by norm_num) ?_ _
  rintro x y ⟨-, h⟩
  rw [abs_eq (by norm_num)]
  omega

end ErdosSwarm.Erdos530SinglePairHPerfect
