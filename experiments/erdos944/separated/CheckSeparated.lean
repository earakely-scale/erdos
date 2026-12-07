import ErdosSwarm

/-! Root-import checks for `ErdosSwarm/Erdos944Separated.lean` (Erdős #944). Lean-checked.

* The three assertions of the task for arbitrary finite `V`: separated neighbourhoods for every
  ordered pair of distinct vertices, the independent-set bound, and the vertex count
  `m(m + 1)(r + 1) ≤ (m − 1)|V| + 1` for `m ≥ 2`, `r ≥ 1`.
* The order lower bounds 18 (`k = 4`, `r = 2`) and 20 (`k = 5`, `r = 2`).
* Finite witnesses: on `G17 = C₁₇(1, 3, 4, 5)` (`k = 5`, `r = 1`) part 1 gives `2 ≤ |N(v) \ N(w)|`
  for every pair; by computation the true minimum is 3, attained at `(0, 2)`. Part 2 is applied to
  the independent set `{0, 2, 8, 10}`. Part 3 is instantiated on `G17` (`40 ≤ 52`), on
  Kitamura's `K4.graph` (`24 ≤ 97`) and on the 37-vertex `squareGraph 3 2 2` (`k = 5`, `r = 2`,
  `60 ≤ 112`, so it has at least 20 vertices).
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u

/-- Part 1, for every ordered pair of distinct vertices: at least `r + 1` neighbours of `v` are not
neighbours of `w`. -/
theorem separated_check {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m r : ℕ} (h : G.IsErdos944 (m + 1) r) :
    ∀ v w : V, v ≠ w → r + 1 ≤ ((G.neighborFinset v).filter (fun u => ¬ G.Adj w u)).card :=
  fun _ _ hvw => succ_le_card_neighbor_not_adj_of_isErdos944 G h hvw

/-- Part 2: an independent set with at least two elements has `|I| + (m + 1)(r + 1) ≤ |V|`. -/
theorem indep_check {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m r : ℕ} (h : G.IsErdos944 (m + 1) r) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hcard : 2 ≤ I.card) :
    I.card + (m + 1) * (r + 1) ≤ Fintype.card V :=
  card_add_mul_le_card_of_isIndepSet G h hI hcard

/-- Part 3, with the task's hypotheses `m ≥ 2` and `r ≥ 1`. -/
theorem count_check {V : Type u} [Fintype V] (G : SimpleGraph V) {m r : ℕ}
    (h : G.IsErdos944 (m + 1) r) (_hm : 2 ≤ m) (hr : 1 ≤ r) :
    m * (m + 1) * (r + 1) ≤ (m - 1) * Fintype.card V + 1 :=
  mul_mul_succ_le_of_isErdos944 G h hr

/-- `k = 4`, `r = 2`: at least 18 vertices, from part 3 (`36 ≤ 2n + 1`). -/
example {V : Type u} [Fintype V] (G : SimpleGraph V) (h : G.IsErdos944 4 2) :
    18 ≤ Fintype.card V := by
  have := count_check (m := 3) (r := 2) G h (by norm_num) (by norm_num)
  omega

/-- `k = 5`, `r = 2`: at least 20 vertices, from part 3 (`60 ≤ 3n + 1`). -/
example {V : Type u} [Fintype V] (G : SimpleGraph V) (h : G.IsErdos944 5 2) :
    20 ≤ Fintype.card V := by
  have := count_check (m := 4) (r := 2) G h (by norm_num) (by norm_num)
  omega

/-- The exported `Nat.card` forms of the two order bounds. -/
example {V : Type u} [Finite V] (G : SimpleGraph V) (h : G.IsErdos944 4 2) : 18 ≤ Nat.card V :=
  eighteen_le_natCard_of_isErdos944_four_two G h

example {V : Type u} [Finite V] (G : SimpleGraph V) (h : G.IsErdos944 5 2) : 20 ≤ Nat.card V :=
  twenty_le_natCard_of_isErdos944_five_two G h

namespace SeparatedCheck

instance : DecidableRel G17.{u}.Adj := fun _ _ => decidable_of_iff _ G17_adj.symm

/-- `G17` is `IsErdos944 5 1` (accepted). -/
theorem G17_isErdos944 : G17.{u}.IsErdos944 5 1 :=
  (isErdos944_one_iff _ _).2 ⟨G17_isCritical, fun e he =>
    Nat.lt_irrefl 1 (G17_one_lt_ncard {e} he |>.trans_eq (Set.ncard_singleton e))⟩

/-- Part 1 on `G17`: `2 ≤ |N(v) \ N(w)|` for every ordered pair of distinct vertices. -/
theorem G17_separated_ge (v w : ULift.{0} (Fin 17)) (hvw : v ≠ w) :
    2 ≤ ((G17.neighborFinset v).filter (fun u => ¬ G17.Adj w u)).card :=
  succ_le_card_neighbor_not_adj_of_isErdos944 (m := 4) (r := 1) G17 G17_isErdos944 hvw

/-- By computation the true minimum on `G17` is 3. -/
theorem G17_separated_min : ∀ v w : ULift.{0} (Fin 17), v ≠ w →
    3 ≤ ((G17.neighborFinset v).filter (fun u => ¬ G17.Adj w u)).card := by
  decide +kernel

/-- It is attained at `(v, w) = (0, 2)`. -/
theorem G17_separated_zero_two :
    ((G17.{0}.neighborFinset ⟨0⟩).filter (fun u => ¬ G17.Adj ⟨2⟩ u)).card = 3 := by
  decide +kernel

/-- `{0, 2, 8, 10}` is independent in `G17`: its differences avoid `±{1, 3, 4, 5}`. -/
theorem G17_indep : G17.{0}.IsIndepSet
    ((({⟨0⟩, ⟨2⟩, ⟨8⟩, ⟨10⟩} : Finset (ULift.{0} (Fin 17)))) : Set (ULift.{0} (Fin 17))) := by
  intro x hx y hy _
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide

/-- Part 2 on `G17`: `4 + 5 * 2 ≤ 17`. -/
example : (({⟨0⟩, ⟨2⟩, ⟨8⟩, ⟨10⟩} : Finset (ULift.{0} (Fin 17)))).card + (4 + 1) * (1 + 1) ≤
    Fintype.card (ULift.{0} (Fin 17)) :=
  card_add_mul_le_card_of_isIndepSet G17 G17_isErdos944 G17_indep (by decide)

/-- Part 3 on `G17` (`k = 5`, `r = 1`): `4 * 5 * 2 = 40 ≤ 3 * 17 + 1 = 52`. -/
example : 4 * (4 + 1) * (1 + 1) ≤ (4 - 1) * Fintype.card (ULift.{0} (Fin 17)) + 1 :=
  mul_mul_succ_le_of_isErdos944 G17 G17_isErdos944 le_rfl

/-- Part 3 on Kitamura's 48-vertex graph (`k = 4`, `r = 1`): `3 * 4 * 2 = 24 ≤ 2 * 48 + 1`. -/
example : 3 * (3 + 1) * (1 + 1) ≤ (3 - 1) * Nat.card (ULift.{0} K4.Vertex) + 1 :=
  mul_mul_succ_le_natCard_of_isErdos944 K4.graph
    ((isErdos944_one_iff _ _).2 ⟨K4.isCritical, K4.no_critical_edge⟩) le_rfl

/-- Part 3 on the 37-vertex `squareGraph 3 2 2` (`k = 5`, `r = 2`): `60 ≤ 3 * 37 + 1`. -/
example : 4 * (4 + 1) * (2 + 1) ≤ (4 - 1) * Nat.card (LargeK.SquareSite 3 2 2) + 1 :=
  mul_mul_succ_le_natCard_of_isErdos944 (LargeK.squareGraph 3 2 2)
    (LargeK.isErdos944_of_hyp944 LargeK.squareGraph_three_two_two_hyp944) (by norm_num)

/-- So that witness has at least 20 vertices; it has 37. -/
example : 20 ≤ Nat.card (LargeK.SquareSite 3 2 2) :=
  twenty_le_natCard_of_isErdos944_five_two (LargeK.squareGraph 3 2 2)
    (LargeK.isErdos944_of_hyp944 LargeK.squareGraph_three_two_two_hyp944)

example : Nat.card (LargeK.SquareSite 3 2 2) = 37 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]; norm_num

end SeparatedCheck

end ErdosSwarm.Erdos944

#print axioms ErdosSwarm.Erdos944.succ_le_card_neighbor_not_adj_of_isErdos944
#print axioms ErdosSwarm.Erdos944.card_add_mul_le_card_of_isIndepSet
#print axioms ErdosSwarm.Erdos944.mul_mul_succ_le_of_isErdos944
#print axioms ErdosSwarm.Erdos944.mul_mul_succ_le_natCard_of_isErdos944
#print axioms ErdosSwarm.Erdos944.eighteen_le_natCard_of_isErdos944_four_two
#print axioms ErdosSwarm.Erdos944.twenty_le_natCard_of_isErdos944_five_two
#print axioms ErdosSwarm.Erdos944.SeparatedCheck.G17_separated_min
