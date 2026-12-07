import ErdosSwarm.Erdos91Five
import ErdosSwarm.Erdos91Seven

/-!
# Erdős #91 for sets of at most seven points

A bijection of two-point sets scales their single positive distance by the ratio of the
two lengths. Together with the classifications for three through seven points, this gives
the sizes up to seven for which the minimizer is unique up to similarity.
-/

namespace ErdosSwarm.Erdos91

open _root_.Erdos91 EuclideanGeometry

/-- At each size at most two, all optimal planar sets are similar. -/
theorem uniqueMinimizer_of_le_two {n : ℕ} (hn : n ≤ 2) : UniqueMinimizer n := by
  classical
  intro A B hA hB
  let e : A ≃ B := Finset.equivOfCardEq (hA.1.trans hB.1.symm)
  by_cases h : n ≤ 1
  · have hsub := Finset.card_le_one_iff_subsingleton_coe.mp (hA.1.trans_le h)
    apply dilationEquivSimilar_of_dist_eq e (r := 1) zero_lt_one
    intro x y
    simp [hsub.allEq x y]
  · have hcard : (Finset.univ : Finset A).card = 2 := by
      rw [Finset.card_univ, Fintype.card_coe, hA.1]
      omega
    obtain ⟨p, q, hpq, hpqA⟩ := Finset.card_eq_two.mp hcard
    have endpoints (x : A) : x = p ∨ x = q := by
      simpa only [hpqA, Finset.mem_insert, Finset.mem_singleton] using Finset.mem_univ x
    have hdA : 0 < dist p q := dist_pos.mpr hpq
    have hdB : 0 < dist (e p) (e q) := dist_pos.mpr (e.injective.ne hpq)
    apply dilationEquivSimilar_of_dist_eq e (div_pos hdB hdA)
    intro x y
    change dist (e x) (e y) = _ * dist x y
    have hscale := (div_mul_cancel₀ (dist (e p) (e q)) hdA.ne').symm
    rcases endpoints x with rfl | rfl <;> rcases endpoints y with rfl | rfl
    · simp
    · exact hscale
    · simpa only [dist_comm] using hscale
    · simp

/-- For sizes up to seven, the minimizer is unique up to similarity exactly at 0, 1, 2, 3 and 5. -/
theorem uniqueMinimizer_iff_of_le_seven {n : ℕ} (hn : n ≤ 7) :
    UniqueMinimizer n ↔ n ∈ ({0, 1, 2, 3, 5} : Finset ℕ) := by
  interval_cases n <;>
    norm_num [uniqueMinimizer_of_le_two, uniqueMinimizer_three, not_uniqueMinimizer_four,
      uniqueMinimizer_five, not_uniqueMinimizer_six, not_uniqueMinimizer_seven]

end ErdosSwarm.Erdos91
