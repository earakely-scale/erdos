import ErdosSwarm.Erdos530Gap.Interval

/-!
# Repeated positive differences in Erdős #530

Equation (8) of §4 of `experiments/erdos530/upper-deletion-constant/NOTES.md` bounds
the total number of pairs of representations of the same positive difference.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset ErdosSwarm.Erdos530Gap

/-- Over all positive differences, the number of pairs of representations is at most
`|A| + 3 e(A)`, where `e(A)` counts strictly increasing additive quadruples in `A`. -/
theorem tsum_choose_two_differenceStarts_le (A : Finset ℕ) :
    (∑' d : ℕ, (differenceStarts A (d + 1)).card.choose 2) ≤
      A.card + 3 * (additiveQuadruples A).card := by
  let M := A.sup id
  calc
    _ = ∑ d ∈ range M, (differenceStarts A (d + 1)).card.choose 2 := by
      apply tsum_eq_sum
      intro d hd
      have hempty : differenceStarts A (d + 1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        have htop : a + (d + 1) ≤ M := le_sup (f := id) (mem_filter.mp ha).2
        exact hd (mem_range.mpr (by omega))
      simp [hempty]
    _ = ∑ d ∈ Icc 1 M, (differenceStarts A d).card.choose 2 := by
      simpa only [Nat.Ico_zero_eq_range, zero_add, Ico_add_one_right_eq_Icc] using
        sum_Ico_add' (fun d => (differenceStarts A d).card.choose 2) 0 M 1
    _ ≤ _ := sum_choose_two_differenceStarts_le A M

end ErdosSwarm.Erdos530Gap78
