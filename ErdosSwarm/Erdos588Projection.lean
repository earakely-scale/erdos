import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Algebra.Module.Submodule.Union

/-!
# A planar projection for finite configurations in Erdős #588

The first coordinate separates the points of a finite set. For a triple of those points with
distinct endpoints, this coordinate determines the only possible parameter of the third point
on the projected line. The second coordinate separates the original points and all the candidate
points obtained from these parameters.
-/

open scoped EuclideanGeometry

namespace ErdosSwarm.Erdos588

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear form avoiding all nonzero differences separates a finite set. -/
private theorem exists_injOn_linearForm {S : Set E} (hS : S.Finite) :
    ∃ f : E →ₗ[ℝ] ℝ, Set.InjOn f S := by
  have : Finite S := hS
  let DistinctPairs := {p : S × S // (p.1 : E) ≠ p.2}
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : DistinctPairs ↦ (p.1.1 : E) - p.1.2) (fun p ↦ sub_ne_zero.mpr p.2)
  refine ⟨f, ?_⟩
  intro x hx y hy heq
  by_contra hne
  exact hf ⟨(⟨x, hx⟩, ⟨y, hy⟩), hne⟩ (by simp [map_sub, heq])

/-- A linear map to the Euclidean plane can be chosen injective on a given finite set,
preserving and reflecting membership in every line through its points. -/
theorem exists_faithful_planar_projection {S : Set E} (hS : S.Finite) :
    ∃ P : E →ₗ[ℝ] ℝ², Set.InjOn P S ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, P z ∈ line[ℝ, P x, P y] ↔ z ∈ line[ℝ, x, y] := by
  have : Finite S := hS
  obtain ⟨f, hf⟩ := exists_injOn_linearForm hS
  let t (x y z : E) := (f z - f x) / (f y - f x)
  let candidate : S × S × S → E := fun ⟨x, y, z⟩ ↦
    AffineMap.lineMap (x : E) (y : E) (t x y z)
  obtain ⟨g, hg⟩ := exists_injOn_linearForm (hS.union (Set.finite_range candidate))
  let P : E →ₗ[ℝ] ℝ² := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi (φ := fun _ : Fin 2 ↦ ℝ) ![f, g]
  refine ⟨P, fun _ hx _ hy heq ↦ hf hx hy (congrArg (fun v : ℝ² ↦ v 0) heq), ?_⟩
  intro x hx y hy z hz
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, hr⟩
    have heq : P (AffineMap.lineMap x y r) = P z := (P.toAffineMap.apply_lineMap x y r).trans hr
    refine ⟨r, hg ?_ (Or.inl hz) (congrArg (fun v : ℝ² ↦ v 1) heq)⟩
    by_cases hxy : x = y
    · subst y
      exact Or.inl (by simpa using hx)
    · have h0 : f (AffineMap.lineMap x y r) = f z := congrArg (fun v : ℝ² ↦ v 0) heq
      have hr0 : r * (f y - f x) + f x = f z := by
        simpa [AffineMap.lineMap_apply_module'] using h0
      have hden : f y - f x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hxy (hf hy hx h).symm)
      have ht : t x y z = r := (div_eq_iff hden).2 (sub_eq_of_eq_add hr0.symm)
      exact Or.inr ⟨(⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩), by simp only [candidate, ht]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, (P.toAffineMap.apply_lineMap x y r).symm⟩

end ErdosSwarm.Erdos588
