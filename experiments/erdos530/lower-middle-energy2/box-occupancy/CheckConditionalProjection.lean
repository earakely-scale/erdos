import ErdosSwarm

/-!
# Root-import examples for conditional collisions

There are 729 linear maps from the three-dimensional space over the field of order three to
its plane. The counts below follow directly from the general collision theorems.
-/

open Finset ErdosSwarm.Erdos530ConditionalProjection ErdosSwarm.Erdos530Monochromatic
open scoped Classical

namespace Erdos530ConditionalProjectionCheck

section

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [Fintype W] [Fintype (V →ₗ[F] W)]

-- Starting with a singleton recovers one target-cardinality factor for a pair.
example [DecidableEq V] [DecidableEq W] (A : Finset V) {a x : V}
    (ha : a ∈ A) (hx : x ∈ A) (hxa : x ≠ a) :
    Fintype.card W * (univ.filter fun L : V →ₗ[F] W =>
      insert x {a} ∈ monoSubsets A L 2).card = Fintype.card (V →ₗ[F] W) := by
  have hout : x ∉ affineSpan F (({a} : Finset V) : Set V) := by
    simpa only [coe_singleton, AffineSubspace.mem_affineSpan_singleton] using hxa
  have hsing (L : V →ₗ[F] W) : {a} ∈ monoSubsets A L 1 := by
    simp [mem_monoSubsets, ha]
  simpa only [card_singleton, hsing, filter_true, card_univ] using
    (card_mono_insert_of_notMem (W := W) A {a} (singleton_nonempty a)
      (singleton_subset_iff.mpr ha) hx hout)

end

private abbrev K := ZMod 3
private abbrev V₃ := Fin 3 → K
private abbrev W₂ := K × K
private abbrev Hom₃₂ := V₃ →ₗ[K] W₂
noncomputable section
local instance : Fintype Hom₃₂ :=
  Fintype.ofEquiv (Fin 3 → W₂) ((Pi.basisFun K (Fin 3)).constr K).toEquiv

private theorem card_hom : Fintype.card Hom₃₂ = 729 := by
  rw [← Fintype.card_congr ((Pi.basisFun K (Fin 3)).constr (M' := W₂) K).toEquiv]
  norm_num [Fintype.card_prod, ZMod.card, K, W₂]

private theorem card_target : Fintype.card W₂ = 9 := by
  norm_num [Fintype.card_prod, ZMod.card, K, W₂]

private def u : V₃ := ![1,0,0]
private def v : V₃ := ![0,1,0]
private def z : V₃ := ![0,0,1]

private theorem u_ne : u ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [u, K] at this

private theorem v_off_line : v - 0 ∉ Submodule.span K {u - 0} := by
  simp only [sub_zero, Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  have := congrFun hc 1
  norm_num [u, v, K] at this

private theorem z_off_plane : z - 0 ∉ Submodule.span K {u - 0, v - 0} := by
  simp only [sub_zero, Submodule.mem_span_pair]
  rintro ⟨c, d, h⟩
  have := congrFun h 2
  change c * 0 + d * 0 = 1 at this
  simp at this

-- Prescribe a nonzero target, before conditioning on any directions.
example : (univ.filter fun L : Hom₃₂ => L u = (1, 2)).card = 81 := by
  have h := card_eval_of_notMem (⊥ : Submodule K V₃)
    (show u ∉ (⊥ : Submodule K V₃) from fun h => u_ne h) ((1, 2) : W₂)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
  simpa only [bot_le, true_and, filter_true, card_univ, card_target, card_hom] using h

-- The distinct triple 0, u, 2u is collinear.
example : (univ.filter fun L : Hom₃₂ => L 0 = L u ∧ L 0 = L (u + u)).card = 81 := by
  have hu := Submodule.mem_span_singleton_self (R := K) u
  have hmem : u + u - 0 ∈ Submodule.span K {u - 0} := by simpa using add_mem hu hu
  have h := card_triple_collision_of_mem (W := W₂) u_ne.symm hmem
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
  simpa only [card_target, card_hom] using h

private theorem plane_count :
    (univ.filter fun L : Hom₃₂ => L 0 = L u ∧ L 0 = L v).card = 9 := by
  have h := card_triple_collision_of_notMem (W := W₂) u_ne.symm v_off_line
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 81)
  simpa only [card_target, card_hom, show (9 : ℕ)^2 = 81 by decide] using h

-- A fourth point in the affine plane preserves all nine collisions.
example :
    (univ.filter fun L : Hom₃₂ => L 0 = L u ∧ L 0 = L v ∧ L 0 = L (u+v)).card = 9 := by
  have hmem : u + v - 0 ∈ Submodule.span K {u - 0, v - 0} := by
    simp only [sub_zero]
    exact add_mem (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [filter_fourth_point_of_mem (W := W₂) hmem, plane_count]

-- A point outside the plane leaves just one of the nine maps, the zero map.
example :
    (univ.filter fun L : Hom₃₂ => L 0 = L u ∧ L 0 = L v ∧ L 0 = L z).card = 1 := by
  have h := card_fourth_point_of_notMem (W := W₂) z_off_plane
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
  simpa only [plane_count, card_target] using h

end

end Erdos530ConditionalProjectionCheck
