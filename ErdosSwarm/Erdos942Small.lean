import ErdosSwarm.Erdos942Limsup

/-! # Bounds for the count of powerful numbers between consecutive squares -/

namespace ErdosSwarm.Erdos942

open _root_.Erdos942

/-- The left endpoint `n²` is powerful and belongs to the interval counted by `h n`. -/
theorem one_le_h (n : ℕ) : 1 ≤ erdos_942.h n := by
  unfold erdos_942.h
  refine Finset.card_pos.mpr ⟨n ^ 2, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_Ico.mpr ⟨le_rfl, Nat.pow_lt_pow_left (Nat.lt_succ_self n) two_ne_zero⟩
  · simpa only [one_pow, mul_one] using powerful_sq_mul_cube n 1

/-- The interval `[n², (n + 1)²)` has exactly `2 * n + 1` elements. -/
theorem h_le (n : ℕ) : erdos_942.h n ≤ 2 * n + 1 := by
  unfold erdos_942.h
  apply (Finset.card_filter_le _ _).trans
  rw [Nat.card_Ico, Nat.sub_le_iff_le_add]
  nlinarith

/-- The zero level set of `h` is empty, hence has natural density zero. -/
theorem hasDensity_h_eq_zero : {n | erdos_942.h n = 0}.HasDensity 0 := by
  have hempty : {n | erdos_942.h n = 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun n => Nat.ne_of_gt (one_le_h n)
  rw [hempty]
  exact Nat.hasDensity_zero_of_finite Set.finite_empty

end ErdosSwarm.Erdos942
