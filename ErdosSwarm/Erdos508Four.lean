import ErdosSwarm.Erdos232Spindle
import FormalConjectures.ErdosProblems.«508»

/-!
# Erdős Problem 508: the Moser spindle bound `4 ≤ χ(ℝ²)`

FC `Erdos508.HadwigerNelsonAtLeast4` asks for `4 ≤ χ(ℝ²)`, where `χ(ℝ²)` is the chromatic number
of `UnitDistancePlaneGraph Set.univ`. We reuse the Moser spindle of `ErdosSwarm.Erdos232.Spindle`
(the seven points `Spindle.p`, the eleven unit-distance pairs `Spindle.E` and their exact
distances `Spindle.norm_sub_eq_one`). Every map `Fin 7 → Fin 3` gives equal values on some
listed pair (`spindle_not_three_colorable`, checked by `decide +kernel` over all `3^7`
maps), so a proper 3-colouring of the plane restricted to the spindle is impossible.

Main result: `hadwigerNelson_ge_four`, in the statement of FC `Erdos508.HadwigerNelsonAtLeast4`.
-/

namespace ErdosSwarm.Erdos508

open SimpleGraph ErdosSwarm.Erdos232

/-- Every 3-colouring of the seven spindle vertices is monochromatic on some listed pair. -/
theorem spindle_not_three_colorable :
    ∀ f : Fin 7 → Fin 3, ∃ i j : Fin 7, Spindle.E i j = true ∧ f i = f j := by
  decide +kernel

/-- **Moser spindle.** The unit distance graph of the plane is not 3-colourable. -/
theorem not_colorable_three :
    ¬ (UnitDistancePlaneGraph (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).Colorable 3 := by
  rintro ⟨C⟩
  obtain ⟨i, j, hE, hij⟩ := spindle_not_three_colorable
    fun i => C ⟨Spindle.p i, Set.mem_univ _⟩
  refine C.valid ?_ hij
  change dist (Spindle.p i) (Spindle.p j) = 1
  rw [dist_eq_norm]
  exact Spindle.norm_sub_eq_one hE

/-- **Moser spindle.** `4 ≤ χ(ℝ²)`, in the statement of FC `Erdos508.HadwigerNelsonAtLeast4`. -/
theorem hadwigerNelson_ge_four :
    4 ≤ (UnitDistancePlaneGraph (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))).chromaticNumber := by
  refine SimpleGraph.le_chromaticNumber_iff_colorable.mpr fun m hm => ?_
  have h3 : ¬ m ≤ 3 := fun h3 => not_colorable_three (hm.mono h3)
  exact_mod_cast (show 4 ≤ m by omega)

end ErdosSwarm.Erdos508
