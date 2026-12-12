import Mathlib
import ErdosSwarm.Erdos1028Upper
import ErdosSwarm.Erdos1028Spencer

/-!
# Erdős #1028: `H n ≍ n^{3/2}`

FC `Erdos1028.erdos_1028` states `(fun n => (H n : ℝ)) =Θ[atTop] fun n => n^{3/2}`. It is the
conjunction of Erdős's upper bound `H n ≪ n^{3/2}` (`Erdos1028Upper`, `H n ≤ 5 n^{3/2}` for
`n ≥ 1`) and the Erdős–Spencer lower bound `n^{3/2} ≪ H n` (`Erdos1028Spencer`,
`n^{3/2} ≤ 86 · H n` for `n ≥ 2`).
-/

namespace ErdosSwarm.Erdos1028

open _root_.Erdos1028

/-- FC `Erdos1028.erdos_1028`: `H n ≍ n^{3/2}`. -/
theorem erdos_1028 : type_of% @_root_.Erdos1028.erdos_1028 := ⟨upper_bound, erdos_spencer⟩

/-- The explicit sandwich `n^{3/2} / 86 ≤ H n ≤ 5 n^{3/2}` for every `n ≥ 2`. -/
theorem rpow_div_le_H_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (3 / 2 : ℝ) / 86 ≤ (H n : ℝ) ∧ (H n : ℝ) ≤ 5 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  refine ⟨?_, H_le n (by omega)⟩
  have := rpow_le_H hn
  linarith

end ErdosSwarm.Erdos1028
