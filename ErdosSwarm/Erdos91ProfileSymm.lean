import ErdosSwarm.Erdos91ProfileEquations
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Finset.Insert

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

/-- Inserting a fresh profile adds its vertex equation and one edge equation per old profile. -/
theorem equations_insert_iff {x y s : R} {S : Finset (Fin 27)} {i : Fin 27} (hi : i ∉ S) :
    Equations x y s (insert i S) ↔
      Equations x y s S ∧ vertex x y s i = 0 ∧ ∀ j ∈ S, edge x y s i j = 0 := by
  constructor
  · intro h
    have hmem := Finset.mem_insert_self i S
    refine ⟨Equations.mono (Finset.subset_insert i S) h, h.1 i hmem, ?_⟩
    intro j hj
    exact h.2 i hmem j (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm
  · rintro ⟨hS, hVertex, hEdge⟩
    refine ⟨(Finset.forall_mem_insert i S _).2 ⟨hVertex, hS.1⟩, ?_⟩
    intro j hj k hk hjk
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact hEdge k (Finset.mem_of_mem_insert_of_ne hk hjk.symm)
    · rcases Finset.mem_insert.mp hk with rfl | hkS
      · exact (edge_comm x y s j _).trans (hEdge j hjS)
      · exact hS.2 j hjS k hkS hjk

end ErdosSwarm.Erdos91.ThreeDistance
