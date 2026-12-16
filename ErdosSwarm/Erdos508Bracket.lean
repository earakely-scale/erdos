import ErdosSwarm.Erdos508Four
import ErdosSwarm.Erdos508Seven

/-!
# The chromatic number of the plane

The seven-colouring gives a finite chromatic number for the unit distance graph of the
plane. The Moser spindle supplies the lower endpoint of the interval `[4, 7]`.
-/

namespace ErdosSwarm.Erdos508

open SimpleGraph

/-- The chromatic number of the plane is a natural number between 4 and 7. -/
theorem hadwigerNelson_mem_Icc :
    ∃ k : ℕ, k ∈ Finset.Icc 4 7 ∧
      (UnitDistancePlaneGraph (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).chromaticNumber = k := by
  obtain ⟨k, hk, hk7⟩ := (ENat.le_natCast_iff (k := 7)).mp hadwigerNelson_le_seven
  refine ⟨k, Finset.mem_Icc.mpr ⟨?_, hk7⟩, hk⟩
  exact ENat.natCast_le_natCast.mp (hk ▸ hadwigerNelson_ge_four)

end ErdosSwarm.Erdos508
