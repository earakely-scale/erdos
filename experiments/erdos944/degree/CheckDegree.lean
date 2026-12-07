import ErdosSwarm

/-! Root-import checks for the Erdős #944 degree bound (`ErdosSwarm/Erdos944Degree.lean`).
Lean-checked: the three task statements, restated token for token, and the exact degrees of the
accepted witnesses `K4.graph` (6-regular, `k = 4`, `r = 1`) and `G17` (8-regular, `k = 5`,
`r = 1`), computed by `decide +kernel` and also derived as lower bounds from
`mul_succ_le_degree_of_isErdos944`. -/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u

/-- The first task statement, restated token for token. -/
theorem le_card_neighbor_color_of_isErdos944_check {V : Type u} [Fintype V] (G : SimpleGraph V)
    {m r : ℕ} (h : G.IsErdos944 (m + 1) r) (v : V)
    (c : (G.induce ({v}ᶜ : Set V)).Coloring (Fin m)) (i : Fin m) :
    r + 1 ≤ {w : ({v}ᶜ : Set V) | G.Adj v w ∧ c w = i}.ncard :=
  le_card_neighbor_color_of_isErdos944 G h v c i

/-- The second task statement, restated token for token. -/
theorem mul_succ_le_degree_of_isErdos944_check {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m r : ℕ} (h : G.IsErdos944 (m + 1) r) (v : V) :
    m * (r + 1) ≤ G.degree v :=
  mul_succ_le_degree_of_isErdos944 G h v

/-- The third task statement, restated token for token. -/
theorem isErdos944_iff_monochromatic_check {V : Type u} [Finite V] (G : SimpleGraph V) {m r : ℕ}
    (hG : G.IsCritical (m + 1)) :
    G.IsErdos944 (m + 1) r ↔
      ∀ c : V → Fin m, r < {e : Sym2 V | e ∈ G.edgeSet ∧ ∀ x ∈ e, ∀ y ∈ e, c x = c y}.ncard :=
  isErdos944_iff_monochromatic G hG

namespace DegreeCheck

instance : DecidableRel K4.graph.{u}.Adj := fun _ _ => decidable_of_iff _ K4.graph_adj_iff.symm

instance : DecidableRel G17.{u}.Adj := fun _ _ => decidable_of_iff _ G17_adj.symm

section KernelPerm

-- Use the direct enumeration of permutations for the kernel computation, as in `Erdos944K4`.
local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

theorem K4_card_neighborSet :
    ∀ v : ULift.{0} K4.Vertex, Fintype.card (K4.graph.neighborSet v) = 6 := by
  decide +kernel

end KernelPerm

/-- Every vertex of Kitamura's graph has degree 6, by computation. -/
theorem K4_degree : ∀ v : ULift.{0} K4.Vertex, K4.graph.degree v = 6 := by
  intro v
  rw [← card_neighborSet_eq_degree]
  convert K4_card_neighborSet v

/-- Every vertex of `G17 = C₁₇(1, 3, 4, 5)` has degree 8, by computation. -/
theorem G17_degree : ∀ v : ULift.{0} (Fin 17), G17.degree v = 8 := by
  decide +kernel

/-- The degree bound gives `3 * 2 = 6 ≤ deg v` for Kitamura's graph (`k = 4`, `r = 1`). -/
theorem K4_degree_ge (v : ULift.{0} K4.Vertex) : 6 ≤ K4.graph.degree v :=
  mul_succ_le_degree_of_isErdos944 (m := 3) (r := 1) K4.graph
    ((isErdos944_one_iff _ _).2 ⟨K4.isCritical, K4.no_critical_edge⟩) v

/-- The degree bound gives `4 * 2 = 8 ≤ deg v` for `G17` (`k = 5`, `r = 1`). -/
theorem G17_degree_ge (v : ULift.{0} (Fin 17)) : 8 ≤ G17.degree v :=
  mul_succ_le_degree_of_isErdos944 (m := 4) (r := 1) G17
    ((isErdos944_one_iff _ _).2 ⟨G17_isCritical, fun e he =>
      Nat.lt_irrefl 1 (G17_one_lt_ncard {e} he |>.trans_eq (Set.ncard_singleton e))⟩) v

/-- So the bound is attained at every vertex of both witnesses. -/
example (v : ULift.{0} K4.Vertex) : K4.graph.degree v = 3 * (1 + 1) := K4_degree v

example (v : ULift.{0} (Fin 17)) : G17.degree v = 4 * (1 + 1) := G17_degree v

end DegreeCheck

end ErdosSwarm.Erdos944

#print axioms ErdosSwarm.Erdos944.le_card_neighbor_color_of_isErdos944
#print axioms ErdosSwarm.Erdos944.mul_succ_le_degree_of_isErdos944
#print axioms ErdosSwarm.Erdos944.isErdos944_iff_monochromatic
#print axioms ErdosSwarm.Erdos944.DegreeCheck.K4_degree
#print axioms ErdosSwarm.Erdos944.DegreeCheck.G17_degree
