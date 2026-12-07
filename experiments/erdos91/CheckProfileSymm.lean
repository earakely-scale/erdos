import ErdosSwarm

/-! Root-import checks for the edge symmetry and unordered-pair criterion for Erdős #91. -/

namespace ErdosSwarm.Erdos91.ThreeDistance

variable {R : Type*} [CommRing R]

example (x y s : R) (i j : Fin 27) : edge x y s i j = edge x y s j i :=
  edge_comm x y s i j

example {x y s : R} {S : Finset (Fin 27)} :
    Equations x y s S ↔ (∀ i ∈ S, vertex x y s i = 0) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → edge x y s i j = 0 :=
  equations_iff_lt

#print axioms edge_comm
#print axioms equations_iff_lt

end ErdosSwarm.Erdos91.ThreeDistance
