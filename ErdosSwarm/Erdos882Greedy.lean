import ErdosSwarm.Erdos882LowerBound

/-!
# Erdős #882: the greedy bound `log₃ n - 1 ≤ maxAntichainCard n`

FC `Erdos882.erdos_882.variants.greedy` states that eventually `logb 3 n - 1 ≤ maxAntichainCard n`.
This follows from the accepted ELRSS bound `lower_bound_explicit`
(`logb 2 n - 1 < maxAntichainCard n` for `n ≥ 1`), because `logb 3 x ≤ logb 2 x` for `x ≥ 1`:
both are `log x` divided by a positive constant, and `log 2 ≤ log 3`.
-/

namespace ErdosSwarm.Erdos882

/-- For `x ≥ 1`, `logb 3 x ≤ logb 2 x`. -/
theorem logb_three_le_logb_two {x : ℝ} (hx : 1 ≤ x) : Real.logb 3 x ≤ Real.logb 2 x := by
  unfold Real.logb
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  exact div_le_div_of_nonneg_left h0 h2 h23

/-- For every `n ≥ 1`, `logb 3 n - 1 < maxAntichainCard n`. -/
theorem greedy_of_pos (n : ℕ) (hn : 0 < n) :
    Real.logb 3 n - 1 < (Erdos882.maxAntichainCard n : ℝ) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := logb_three_le_logb_two h1
  have := lower_bound_explicit n hn
  linarith

/-- **Erdős #882, greedy bound** (FC `erdos_882.variants.greedy`). -/
theorem greedy : type_of% @_root_.Erdos882.erdos_882.variants.greedy :=
  Filter.eventually_atTop.2 ⟨1, fun n hn => (greedy_of_pos n hn).le⟩

end ErdosSwarm.Erdos882
