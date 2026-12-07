import ErdosSwarm.Erdos91ProfileEquations
import Mathlib.Algebra.Ring.Commute

/-! # Symmetry of the three-distance profile equations for Erdős #91 -/

namespace ErdosSwarm.Erdos91.ThreeDistance

variable {R : Type*} [CommRing R]

/-- Swapping the profiles reverses both coordinate differences and preserves their squares. -/
theorem edge_comm (x y s : R) (i j : Fin 27) : edge x y s i j = edge x y s j i := by
  simp only [edge, pair, phi, sub_sq_comm]

/-- It suffices to check the edge equation once for each unordered pair of profiles. -/
theorem equations_iff_lt {x y s : R} {S : Finset (Fin 27)} :
    Equations x y s S ↔ (∀ i ∈ S, vertex x y s i = 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → edge x y s i j = 0 := by
  constructor
  · intro h
    exact ⟨h.1, fun i hi j hj hij => h.2 i hi j hj hij.ne⟩
  · rintro ⟨hVertex, hEdge⟩
    refine ⟨hVertex, ?_⟩
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hEdge i hi j hj hlt
    · exact (edge_comm x y s i j).trans (hEdge j hj i hi hgt)

end ErdosSwarm.Erdos91.ThreeDistance
