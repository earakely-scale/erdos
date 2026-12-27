import ErdosSwarm.Erdos530HPerfectPieces
import ErdosSwarm.Erdos530MobiusPacking
import ErdosSwarm.Erdos530MobiusRoute
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Erdős #530: of two disjoint parts of a routed Möbius grid, one is h-perfect

This carries the crossing fact `exists_mem_support_of_odd` for the grid `mob k`, `k` odd, to the graphs `routed` in which
each edge is replaced by a path of odd length `2 * s e + 3`. It formalises the conclusion of
`experiments/erdos530/upper-terminal-hperfect/EP2.md` §2 for those graphs.

**Lean-checked here:**

* `colorable_routed_induce`: if the grid vertices in `A` induce a 2-colourable subgraph of `G`, then `A` induces a
  2-colourable subgraph of the routed graph;
* `hPerfect_or_of_disjoint`: if any two odd closed walks of `G` share a vertex, then of two disjoint vertex sets of the
  routed graph at least one induces an h-perfect subgraph;
* `nu_routed_mob`: the case `G = mob k`, `k` odd. This is the upper bound `ν_nhp ≤ 1` for the `routed` graphs of `mob k`:
  they have no two vertex-disjoint induced subgraphs that are both not h-perfect.

**The proof.** Colour the interior of a route by the distance to its source if that is in `A`, otherwise by the distance
to its target if that is in `A`, starting from the colour of that end. The two ends of a route that are both in `A` have
different colours, which fits the odd length of the route. If the part of the routed graph in `A` is not h-perfect, it is
not 2-colourable, since bipartite graphs are h-perfect. So `G` has an odd closed walk on the grid vertices of `A`.

**Not proved here:** that the integer host `G[X]` of EP2 is such a `routed` graph. That identification stays on paper.
This module changes no bound on Sidon subsets, so the bounds known for Erdős #530 are the same as before.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

open Erdos530HPerfect

/-- A 2-colouring of the part of `G` in `A` extends along the routes to the part of the routed graph in `A`. -/
theorem colorable_routed_induce {V E : Type*} {G : SimpleGraph V} (src tgt : E → V) (s : E → ℕ)
    (hE : ∀ e, G.Adj (src e) (tgt e)) (A : Set (V ⊕ (Σ e : E, Fin (2 * s e + 2))))
    (h : (G.induce {v | .inl v ∈ A}).Colorable 2) :
    ((routed src tgt s).induce A).Colorable 2 := by
  classical
  obtain ⟨c₀⟩ := h
  let c : (G.induce {v | .inl v ∈ A}).Coloring Bool := SimpleGraph.recolorOfEquiv _ finTwoEquiv c₀
  -- the colour of a grid vertex
  let d : V → Bool := fun v => if hv : .inl v ∈ A then c ⟨v, hv⟩ else false
  have hd : ∀ u v, .inl u ∈ A → .inl v ∈ A → G.Adj u v → d v = !d u := by
    intro u v hu hv huv
    have h1 : c ⟨u, hu⟩ ≠ c ⟨v, hv⟩ := c.valid huv
    simp only [d, dif_pos hu, dif_pos hv]
    revert h1
    cases c ⟨u, hu⟩ <;> cases c ⟨v, hv⟩ <;> simp
  -- the colour at position `j` of the route `e`
  let K : E → ℕ → Bool := fun e j =>
    if .inl (src e) ∈ A then xor (d (src e)) j.bodd
    else if .inl (tgt e) ∈ A then xor (d (tgt e)) (2 * s e + 3 - j).bodd
    else j.bodd
  let F : V ⊕ (Σ e : E, Fin (2 * s e + 2)) → Bool := Sum.elim d fun q => K q.1 (q.2.val + 1)
  have hF : ∀ e j, j ≤ 2 * s e + 3 → rv src tgt s e j ∈ A → F (rv src tgt s e j) = K e j := by
    intro e j hj hA
    by_cases h0 : j = 0
    · subst h0
      have hr : rv src tgt s e 0 = .inl (src e) := by simp [rv]
      rw [hr] at hA ⊢
      simp [F, K, hA]
    by_cases hi : j - 1 < 2 * s e + 2
    · have hr : rv src tgt s e j = .inr ⟨e, ⟨j - 1, hi⟩⟩ := by simp [rv, h0, hi]
      rw [hr]
      change K e (j - 1 + 1) = K e j
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    · obtain rfl : j = 2 * s e + 3 := by omega
      have hr : rv src tgt s e (2 * s e + 3) = .inl (tgt e) := by simp [rv]
      rw [hr] at hA ⊢
      by_cases hs : .inl (src e) ∈ A
      · have := hd _ _ hs hA (hE e)
        simp [F, K, hs, this]
      · simp [F, K, hs, hA]
  have hK : ∀ e j, j ≤ 2 * s e + 2 → K e j ≠ K e (j + 1) := by
    intro e j hj
    have hL : 2 * s e + 3 - j = (2 * s e + 3 - (j + 1)) + 1 := by omega
    simp only [K]
    rw [hL]
    split_ifs <;> simp
  have hstep : ∀ e j, j ≤ 2 * s e + 2 → rv src tgt s e j ∈ A → rv src tgt s e (j + 1) ∈ A →
      F (rv src tgt s e j) ≠ F (rv src tgt s e (j + 1)) := by
    intro e j hj h1 h2
    rw [hF e j (by omega) h1, hF e (j + 1) (by omega) h2]
    exact hK e j hj
  have C : ((routed src tgt s).induce A).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun x => F x.1) (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hxy' : (routed src tgt s).Adj x y := hxy
      rw [routed, SimpleGraph.fromRel_adj] at hxy'
      rcases hxy'.2 with ⟨e, j, hj, rfl, rfl⟩ | ⟨e, j, hj, rfl, rfl⟩
      · exact hstep e j hj hx hy
      · exact (hstep e j hj hy hx).symm)
  simpa using C.colorable

/-- If any two odd closed walks of `G` share a vertex, then of two disjoint parts of the routed graph one is h-perfect. -/
theorem hPerfect_or_of_disjoint {V E : Type*} [Finite V] [Finite E] {G : SimpleGraph V}
    (src tgt : E → V) (s : E → ℕ) (hE : ∀ e, G.Adj (src e) (tgt e))
    (hG : ∀ {u v : V} (p : G.Walk u u) (q : G.Walk v v), Odd p.length → Odd q.length →
      ∃ w, w ∈ p.support ∧ w ∈ q.support)
    {A B : Set (V ⊕ (Σ e : E, Fin (2 * s e + 2)))} (hAB : Disjoint A B) :
    HPerfect ((routed src tgt s).induce A) ∨ HPerfect ((routed src tgt s).induce B) := by
  have key : ∀ C : Set (V ⊕ (Σ e : E, Fin (2 * s e + 2))),
      ¬ HPerfect ((routed src tgt s).induce C) →
      ∃ (u : V) (p : G.Walk u u), Odd p.length ∧ ∀ v ∈ p.support, .inl v ∈ C := by
    intro C hC
    have h2 : ¬ (G.induce {v | .inl v ∈ C}).Colorable 2 := fun h => by
      obtain ⟨c⟩ := colorable_routed_induce src tgt s hE C h
      exact hC (hPerfect_of_coloring_bool
        ((SimpleGraph.recolorOfEquiv _ finTwoEquiv) c))
    rw [SimpleGraph.two_colorable_iff_forall_loop_even] at h2
    push Not at h2
    obtain ⟨u, p, hp⟩ := h2
    let f : G.induce {v | .inl v ∈ C} →g G := ⟨Subtype.val, fun h => h⟩
    refine ⟨f u, p.map f, ?_, fun v hv => ?_⟩
    · rw [SimpleGraph.Walk.length_map]
      exact Nat.not_even_iff_odd.1 hp
    · rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
      obtain ⟨w, -, rfl⟩ := hv
      exact w.2
  by_contra! h
  obtain ⟨u, p, hp, hpA⟩ := key A h.1
  obtain ⟨v, q, hq, hqB⟩ := key B h.2
  obtain ⟨w, hw, hw'⟩ := hG p q hp hq
  exact Set.disjoint_left.1 hAB (hpA w hw) (hqB w hw')

/-- `ν_nhp ≤ 1` for the routed graphs of `mob k`, `k` odd: of two disjoint parts one is h-perfect. -/
theorem nu_routed_mob {k : ℕ} (hk : Odd k)
    (s : {e : (Fin k × Fin k) × (Fin k × Fin k) //
      (mob k).Adj e.1 e.2 ∧ toLex e.1 < toLex e.2} → ℕ)
    {A B : Set _} (hAB : Disjoint A B) :
    HPerfect ((routed (fun e => e.1.1) (fun e => e.1.2) s).induce A) ∨
      HPerfect ((routed (fun e => e.1.1) (fun e => e.1.2) s).induce B) :=
  hPerfect_or_of_disjoint (G := mob k) _ _ s (fun e => e.2.1)
    (fun p q hp hq => exists_mem_support_of_odd hk p q hp hq) hAB

end ErdosSwarm.Erdos530MobiusGrid
