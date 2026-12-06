import ErdosSwarm.Erdos955AliquotRatioDistribution
import ErdosSwarm.Erdos955InjectiveContraction

/-!
# Periodic aliquot inputs and odd abundant numbers

The aliquot sum is a bijection on its periodic points. Hence the periodic
points admit preimages at every depth, and their nonincreasing steps start on
a set of density zero. Every remaining periodic point outside the odd abundant
numbers is even and nondeficient in the persistent range, another set of
density zero. The period may depend on the point throughout.
-/

namespace ErdosSwarm.Erdos955

open Filter
open _root_.Erdos955 (s)

/-- Odd numbers whose sum of proper divisors strictly exceeds the number. -/
def oddAbundant : Set ℕ := {n | Odd n ∧ n < s n}

/-- Every periodic point has an aliquot preimage at every finite depth. -/
theorem periodicPts_subset_persistentAliquotRange :
    Function.periodicPts s ⊆ persistentAliquotRange :=
  Set.subset_iInter fun k => ((Function.bijOn_periodicPts s).surjOn.iterate k).subset_range

/-- Periodic aliquot inputs outside the odd abundant numbers have natural density zero. -/
theorem hasDensity_zero_periodicPts_sdiff_oddAbundant :
    (Function.periodicPts s \ oddAbundant).HasDensity 0 := by
  have hbij := Function.bijOn_periodicPts s
  have hcover : Function.periodicPts s \ oddAbundant ⊆
      (Function.periodicPts s ∩ {n : ℕ | s n ≤ n}) ∪
      (persistentAliquotRange ∩ {n : ℕ | Even n ∧ n ≤ s n}) := by
    rintro n ⟨hperiodic, hexcluded⟩
    rcases le_or_gt (s n) n with hnoninc | habundant
    · exact Or.inl ⟨hperiodic, hnoninc⟩
    · exact Or.inr ⟨periodicPts_subset_persistentAliquotRange hperiodic,
        Nat.not_odd_iff_even.mp (fun ho => hexcluded ⟨ho, habundant⟩), habundant.le⟩
  have hsum := (hasDensity_zero_nonincreasing_aliquot_of_injOn hbij.mapsTo hbij.injOn).add
    hasDensity_zero_persistentAliquotRange_inter_even_nondeficient
  exact tendsto_const_nhds.squeeze (by simpa only [add_zero] using hsum)
    (fun _ => by positivity) (partialDensity_le_add_of_subset_union hcover)

/-- The odd abundant periodic inputs give the full upper density of the periodic points. -/
theorem upperDensity_periodicPts_eq_inter_oddAbundant :
    (Function.periodicPts s).upperDensity =
      (Function.periodicPts s ∩ oddAbundant).upperDensity := by
  let P := Function.periodicPts s
  have hz : (P \ oddAbundant).upperDensity = 0 :=
    hasDensity_zero_periodicPts_sdiff_oddAbundant.limsup_eq
  apply le_antisymm
  · simpa only [hz, add_zero] using
      upperDensity_le_add_of_subset_union (Set.inter_union_sdiff P oddAbundant).ge
  · exact limsup_le_limsup (.of_forall (partialDensity_mono_nat Set.inter_subset_left))
      (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity)
      (isBoundedUnder_of ⟨1, P.partialDensity_le_one Set.univ⟩)

/-- The odd abundant periodic inputs also give the full lower density of the periodic points. -/
theorem lowerDensity_periodicPts_eq_inter_oddAbundant :
    (Function.periodicPts s).lowerDensity =
      (Function.periodicPts s ∩ oddAbundant).lowerDensity := by
  let P := Function.periodicPts s
  let E := P \ oddAbundant
  let B := P ∩ oddAbundant
  have hz : E.upperDensity = 0 := hasDensity_zero_periodicPts_sdiff_oddAbundant.limsup_eq
  refine le_antisymm ?_ (lowerDensity_mono_nat Set.inter_subset_left)
  calc
    P.lowerDensity ≤ liminf (E.partialDensity Set.univ + B.partialDensity Set.univ) atTop :=
      liminf_le_liminf (.of_forall (partialDensity_le_add_of_subset_union
        (Set.sdiff_union_inter P oddAbundant).ge))
        (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
        (isCoboundedUnder_ge_of_le atTop fun X =>
          add_le_add (E.partialDensity_le_one Set.univ X) (B.partialDensity_le_one Set.univ X))
    _ ≤ E.upperDensity + B.lowerDensity := liminf_add_le
      (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
      (isBoundedUnder_of ⟨1, E.partialDensity_le_one Set.univ⟩)
      (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
      (isCoboundedUnder_ge_of_le atTop (B.partialDensity_le_one Set.univ))
    _ = B.lowerDensity := by rw [hz, zero_add]

end ErdosSwarm.Erdos955
