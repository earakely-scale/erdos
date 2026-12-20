import ErdosSwarm.Erdos186Bosznay

/-!
# Growth and small values of the non-averaging set maximum

In Erdős #186, `F N` is the largest size of a non-averaging subset of `{1, …, N}`.
Inclusion of intervals gives monotonicity, so the two endpoint computations determine
every value from five through nine.
-/

open Filter

namespace ErdosSwarm.Erdos186Mono

/-- Enlarging the interval preserves every admissible subset. -/
theorem monotone_F : Monotone Erdos186.F := by
  intro M N h
  unfold Erdos186.F
  exact Finset.sup_mono (Finset.filter_subset_filter _
    (Finset.powerset_mono.mpr (Finset.Icc_subset_Icc_right h)))

/-- The maximum is at most the cardinality of the ambient interval. -/
theorem F_le_id (N : ℕ) : Erdos186.F N ≤ N := by
  apply Finset.sup_le
  intro A hA
  simpa using Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)

/-- Bosznay's construction gives arbitrarily large non-averaging sets. -/
theorem tendsto_F_atTop : Tendsto Erdos186.F atTop atTop := by
  exact tendsto_atTop_atTop.mpr fun m => ⟨3 * m ^ 4, fun _ h => ErdosSwarm.Erdos186.le_F h⟩

/-- The largest non-averaging subset of the first five positive integers has size four. -/
theorem F_five_eq_four : Erdos186.F 5 = 4 := by decide +kernel

/-- The largest non-averaging subset of the first nine positive integers has size four. -/
theorem F_nine_eq_four : Erdos186.F 9 = 4 := by decide +kernel

/-- The maximum stays at four throughout the interval from five to nine. -/
theorem F_eq_four_of_le {N : ℕ} (h5 : 5 ≤ N) (h9 : N ≤ 9) : Erdos186.F N = 4 := by
  exact le_antisymm ((monotone_F h9).trans F_nine_eq_four.le)
    (F_five_eq_four.ge.trans (monotone_F h5))

end ErdosSwarm.Erdos186Mono
