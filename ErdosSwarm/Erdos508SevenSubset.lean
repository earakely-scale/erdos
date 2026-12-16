import ErdosSwarm.Erdos508Seven

/-!
# Seven colours for subsets of the plane

Inclusion into the plane preserves unit distances, so Isbell's colouring restricts
to every set of points.
-/

namespace ErdosSwarm.Erdos508

open SimpleGraph

/-- Every unit distance graph in the plane is 7-colourable. -/
theorem colorable_seven_of_set (S : Set (EuclideanSpace ℝ (Fin 2))) :
    (UnitDistancePlaneGraph S).Colorable 7 :=
  colorable_seven.of_hom
    { toFun := Set.inclusion (Set.subset_univ S)
      map_rel' := fun h => h }

/-- Every unit distance graph in the plane has chromatic number at most 7. -/
theorem chromaticNumber_le_seven (S : Set (EuclideanSpace ℝ (Fin 2))) :
    (UnitDistancePlaneGraph S).chromaticNumber ≤ 7 :=
  (colorable_seven_of_set S).chromaticNumber_le

end ErdosSwarm.Erdos508
