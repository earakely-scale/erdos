import FormalConjectures.ErdosProblems.«669»
import ErdosSwarm.Erdos588Monotone

/-!
# Monotonicity in the number of points for Erdős problem 669

Adding any new point preserves each line with at least `k` points. Choosing the new point
outside every line spanned by the original set also preserves each line with exactly `k` points.
-/

open EuclideanGeometry

namespace ErdosSwarm.Erdos669

/-- The maximum number of lines containing at least `k` points is monotone in the set size. -/
theorem monotone_maxLinesAtLeast (k : ℕ) : Monotone (_root_.Erdos669.maxLinesAtLeast k) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  apply csSup_le'
  rintro _ ⟨S, rfl, rfl⟩
  obtain ⟨p, hp⟩ := S.exists_notMem
  refine le_csSup_of_le (_root_.Erdos669.lineCountsAtLeast_bddAbove k _)
    ⟨insert p S, Finset.card_insert_of_notMem hp, rfl⟩ ?_
  rw [Finset.coe_insert]
  have hfin := S.finite_toSet.insert p
  apply Set.ncard_le_ncard
  · rintro L ⟨⟨a, ha, b, hb, hab, rfl⟩, hk⟩
    refine ⟨⟨a, Set.mem_insert_of_mem _ ha, b, Set.mem_insert_of_mem _ hb, hab, rfl⟩, hk.trans ?_⟩
    exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.subset_insert p _))
      (hfin.inter_of_right _)
  · refine (hfin.image2 (fun a b ↦ affineSpan ℝ {a, b}) hfin).subset ?_
    rintro L ⟨⟨a, ha, b, hb, -, rfl⟩, -⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- The maximum number of lines containing exactly `k` points is monotone in the set size. -/
theorem monotone_maxLinesExactly (k : ℕ) : Monotone (_root_.Erdos669.maxLinesExactly k) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  apply csSup_le'
  rintro _ ⟨S, rfl, rfl⟩
  obtain ⟨p, hp, hlines⟩ := Erdos588.exists_notMem_forall_notMem_line S.finite_toSet
  refine le_csSup_of_le (_root_.Erdos669.lineCountsExactly_bddAbove k _)
    ⟨insert p S, Finset.card_insert_of_notMem hp, rfl⟩ ?_
  rw [Finset.coe_insert]
  exact Set.ncard_le_ncard
    (Erdos588.linesWithPointsFor_subset_insert k (fun a ha b hb _ ↦ hlines a ha b hb))
    (Erdos588.finite_linesWithPointsFor k (S.finite_toSet.insert p))

end ErdosSwarm.Erdos669
