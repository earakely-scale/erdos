import ErdosSwarm.Erdos944Grid
import ErdosSwarm.Erdos944Criterion

/-!
# Dirac's conjecture when the predecessor of the chromatic number is composite

For `a, b ≥ 2`, the cyclic grid has `4ab + 1` vertices. Removing any vertex leaves a
`2a × 2b` rectangle tiled by `ab` independent squares. The independence bound for
single-edge deletions in `Erdos944Grid` and the coloring criterion in `Erdos944Criterion`
then give a vertex-critical graph of chromatic number `ab + 1`.

The pinned Formal Conjectures statement credits J. J. Lattanzio, *A note on a conjecture
of Dirac*, Discrete Mathematics (2002), 323–330.
-/

namespace ErdosSwarm.Erdos944

open SimpleGraph

universe u

/-- A point of the two-by-two square indexed by `c` in the rectangle following `v`. -/
private def squarePoint {a b : ℕ} (v : GridSite a b) (c : Fin a × Fin b) (i j : Fin 2) :
    GridSite a b :=
  v + 1 + (((2 * c.1.val + i.val) + (2 * a) * (2 * c.2.val + j.val) : ℕ) : GridSite a b)

private theorem exists_squarePoint {a b : ℕ} (ha : 0 < a) {v x : GridSite a b} (hx : x ≠ v) :
    ∃ (c : Fin a × Fin b) (i j : Fin 2), x = squarePoint v c i j := by
  let z := x - v
  have hz : 0 < z.val := ZMod.val_pos.mpr (sub_ne_zero.mpr hx)
  let t := z.val - 1
  have hsucc : t + 1 = z.val := Nat.sub_add_cancel hz
  have ht : t < 4 * a * b := by
    have hmod : z.val < 4 * a * b + 1 := z.val_lt
    omega
  let w := 2 * a
  let col := t % w
  let row := t / w
  have hw : 0 < w := Nat.mul_pos (by decide) ha
  have hcol : col < 2 * a := Nat.mod_lt t hw
  have hrow : row < 2 * b := by
    apply (Nat.div_lt_iff_lt_mul hw).2
    calc
      t < 4 * a * b := ht
      _ = 2 * b * w := by dsimp [w]; ring
  let c : Fin a × Fin b := (⟨col / 2, by omega⟩, ⟨row / 2, by omega⟩)
  let i : Fin 2 := ⟨col % 2, Nat.mod_lt _ (by decide)⟩
  let j : Fin 2 := ⟨row % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, i, j, ?_⟩
  have hc : 2 * c.1.val + i.val = col := by dsimp [c, i]; omega
  have hr : 2 * c.2.val + j.val = row := by dsimp [c, j]; omega
  have ht' : col + w * row = t := Nat.mod_add_div t w
  unfold squarePoint
  rw [hc, hr, show 2 * a = w from rfl, ht']
  have hcast := congrArg (fun n : ℕ => (n : GridSite a b)) hsucc
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hcast
  dsimp [z] at hcast
  linear_combination -hcast

private theorem squarePoint_near {a b : ℕ} (v : GridSite a b) (c : Fin a × Fin b)
    (i j i' j' : Fin 2) :
    GridNear a b (squarePoint v c i j) (squarePoint v c i' j') := by
  have hbit (s t : Fin 2) : |(s.val : ℤ) - t.val| ≤ 1 := by
    have hs := s.isLt
    have ht := t.isLt
    rw [abs_le]
    omega
  apply gridNear_iff.mpr
  refine ⟨(i'.val : ℤ) - i.val, (j'.val : ℤ) - j.val, hbit _ _, hbit _ _, ?_⟩
  unfold squarePoint
  push_cast
  ring

private theorem punctured_colorable {a b : ℕ} (ha : 0 < a) {V : Type*} (e : V ≃ GridSite a b)
    (v : V) : (((gridGraph a b).comap e).induce {v}ᶜ).Colorable (a * b) := by
  classical
  choose c i j hpos using fun x : ({v}ᶜ : Set V) =>
    exists_squarePoint ha (e.injective.ne x.property)
  refine ⟨Coloring.mk (fun x => finProdFinEquiv (c x)) ?_⟩
  intro x y hxy heq
  have hc := finProdFinEquiv.injective heq
  change (gridGraph a b).Adj (e x.val) (e y.val) at hxy
  rw [hpos x, hpos y, hc] at hxy
  exact hxy (squarePoint_near _ _ _ _ _ _)

/-- Relabeling vertices carries an independent set after deleting `p` to an independent
set of the same size after deleting the image of `p`. -/
private theorem indep_bound_comap {V W : Type*} (e : V ≃ W) {G : SimpleGraph W}
    (hind : ∀ (p : Sym2 W) (s : Finset W), (G.deleteEdges {p}).IsIndepSet s → s.card ≤ 4)
    (p : Sym2 V) (s : Finset V)
    (hs : ((G.comap e).deleteEdges {p}).IsIndepSet s) : s.card ≤ 4 := by
  classical
  have hmap : (G.deleteEdges {p.map e}).IsIndepSet (s.map e.toEmbedding : Finset W) := by
    intro x hx y hy hne hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    apply hs ha hb (fun h => hne (congrArg e h))
    rw [deleteEdges_adj] at hxy ⊢
    refine ⟨hxy.1, ?_⟩
    intro hpair
    change s(a, b) = p at hpair
    exact hxy.2 (congrArg (Sym2.map e) hpair)
  simpa using hind (p.map e) _ hmap

private theorem gridGraph_isErdos944_comap {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {V : Type*} [Fintype V] (e : V ≃ GridSite a b) :
    _root_.Erdos944.SimpleGraph.IsErdos944 ((gridGraph a b).comap e) (a * b + 1) 1 := by
  apply isErdos944_one_of_indep _ 4 (a * b)
  · rw [Fintype.card_congr e, show Fintype.card (GridSite a b) = 4 * a * b + 1 from ZMod.card _,
      Nat.mul_assoc]
  · exact indep_bound_comap e (card_le_four_of_indep_deleteEdge ha hb)
  · exact punctured_colorable (by omega) e

/-- Deleting any vertex permits a coloring by the `ab` two-by-two squares. -/
theorem gridGraph_colorable_delete_vertex {a b : ℕ} (ha : 0 < a) (v : GridSite a b) :
    ((gridGraph a b).induce {v}ᶜ).Colorable (a * b) :=
  punctured_colorable ha (Equiv.refl _) v

/-- The cyclic grid is vertex-critical at `ab + 1` and retains that chromatic number
after deleting any one edge. -/
theorem gridGraph_isErdos944 {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    _root_.Erdos944.SimpleGraph.IsErdos944 (gridGraph a b) (a * b + 1) 1 :=
  gridGraph_isErdos944_comap ha hb (Equiv.refl _)

/-- Lattanzio's solved variant of Dirac's conjecture for composite `k - 1`. -/
theorem dirac_conjecture_k_sub_one_not_prime :
    type_of% @_root_.Erdos944.erdos_944.variants.dirac_conjecture.k_sub_one_not_prime.{u} := by
  intro k hk hprime
  obtain ⟨a, ⟨b, hab⟩, ha, halt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega)).mp hprime
  have hb : 2 ≤ b := by
    by_contra! h
    have hle : a * b ≤ a := by
      simpa using Nat.mul_le_mul_left a (show b ≤ 1 by omega)
    omega
  rw [show k = a * b + 1 by omega]
  exact ⟨ULift.{u} (GridSite a b), (gridGraph a b).comap Equiv.ulift,
    gridGraph_isErdos944_comap ha hb Equiv.ulift⟩

end ErdosSwarm.Erdos944
