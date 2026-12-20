import ErdosSwarm.Erdos270Small

/-!
# An upper bound for the Erdős #270 series

When each product has at least two factors, its reciprocal is bounded by
the corresponding term for the constant two function.
-/

open Finset

namespace ErdosSwarm.Erdos270Bound

/-- If every value of `f` is at least two, the series sums to at most one half. -/
theorem series_le_half (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ f n) : Erdos270.series f ≤ 1 / 2 := by
  let term (n k : ℕ) : ℝ := (∏ i ∈ Icc (n + 2) (n + 1 + k), (i : ℝ))⁻¹
  have hsum : (∑' n, term n 2) = 1 / 2 := Erdos270Small.series_two
  have hs : Summable (fun n => term n 2) := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at hsum
    norm_num at hsum
  have hle (n : ℕ) : term n (f (n + 1)) ≤ term n 2 := by
    apply inv_anti₀
    · apply prod_pos
      intro i hi
      exact Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (mem_Icc.mp hi).1)
    · apply prod_le_prod_of_subset_of_one_le
      · exact Icc_subset_Icc le_rfl (Nat.add_le_add_left (hf (n + 1)) _)
      · exact fun i _ => Nat.cast_nonneg i
      · intro i hi _
        exact_mod_cast (show 1 ≤ i from le_trans (by omega) (mem_Icc.mp hi).1)
  have hs_f := hs.of_nonneg_of_le (fun n => by dsimp [term]; positivity) hle
  exact (hs_f.tsum_le_tsum hle hs).trans hsum.le

end ErdosSwarm.Erdos270Bound
