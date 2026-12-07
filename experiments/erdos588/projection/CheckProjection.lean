import ErdosSwarm

/-! # Checks for the planar projection in Erdős #588 -/

open scoped EuclideanGeometry
open ErdosSwarm.Erdos588

example {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} (hS : S.Finite) :
    ∃ P : E →ₗ[ℝ] ℝ², Set.InjOn P S ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, P z ∈ line[ℝ, P x, P y] ↔ z ∈ line[ℝ, x, y] :=
  exists_faithful_planar_projection hS

namespace CheckProjection

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)
private noncomputable def a : Space3 := !₂[1, 0, 0]
private noncomputable def b : Space3 := !₂[0, 1, 0]
private noncomputable def c : Space3 := !₂[0, 0, 1]
private noncomputable def S : Set Space3 := {0, a, (2 : ℝ) • a, b, c}

/-- The origin and the three coordinate vectors span the ambient space. Doubling the first
vector gives three distinct collinear points. The third vector leaves that line, and the
second vector lies outside the line whose two endpoints are the origin. -/
example :
    ∃ P : Space3 →ₗ[ℝ] ℝ², Set.InjOn P S ∧
      P ((2 : ℝ) • a) ∈ line[ℝ, P 0, P a] ∧
      P c ∉ line[ℝ, P 0, P a] ∧
      P b ∉ line[ℝ, P 0, P 0] ∧ P 0 ∈ line[ℝ, P 0, P 0] := by
  have hS : S.Finite := by simp [S]
  have h0 : (0 : Space3) ∈ S := by simp [S]
  have ha : a ∈ S := by simp [S]
  have h2a : (2 : ℝ) • a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  have hc : c ∈ S := by simp [S]
  obtain ⟨P, hinj, hline⟩ := exists_faithful_planar_projection hS
  refine ⟨P, hinj, (hline 0 h0 a ha _ h2a).2 ?_, ?_, ?_, ?_⟩
  · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      ⟨2, by simp [AffineMap.lineMap_apply_module']⟩
  · intro h
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ((hline 0 h0 a ha c hc).1 h)
    have ha₂ : a 2 = 0 := rfl
    have hc₂ : c 2 = 1 := rfl
    have hcoord : r * 0 = (1 : ℝ) := by
      simpa only [AffineMap.lineMap_apply_module', sub_zero, add_zero, PiLp.smul_apply,
        smul_eq_mul, ha₂, hc₂] using congrArg (fun v : Space3 ↦ v 2) hr
    simp at hcoord
  · intro h
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ((hline 0 h0 0 h0 b hb).1 h)
    have hcoord := congrArg (fun v : Space3 ↦ v 1) hr
    norm_num [AffineMap.lineMap_same_apply, b] at hcoord
  · exact (hline 0 h0 0 h0 0 h0).2 (left_mem_affineSpan_pair _ _ _)

end CheckProjection

#print axioms ErdosSwarm.Erdos588.exists_faithful_planar_projection
