import Mathlib
import FormalConjectures.ErdosProblems.«699»
import ErdosSwarm.Erdos961SylvesterSchur

/-!
# Erdős Problem 699: the Sylvester–Schur statement

The Formal Conjectures file for Erdős #699 states the Sylvester–Schur theorem as
`Erdos699.sylvester_schur`: for `1 ≤ i ≤ n / 2` some prime `p > i` divides `C(n, i)`.

This is the accepted `ErdosSwarm.Erdos961.sylvester_schur` (for `0 < k` and `2k ≤ n`, a prime
`p > k` divides `C(n, k)`), since `i ≤ n / 2` gives `2i ≤ n`.
-/

namespace ErdosSwarm.Erdos699

/-- **Sylvester–Schur**, in the form of `Erdos699.sylvester_schur`. -/
theorem sylvester_schur : type_of% @_root_.Erdos699.sylvester_schur := by
  intro n i hi hi_half
  exact ErdosSwarm.Erdos961.sylvester_schur (n := n) (k := i) hi (by omega)

end ErdosSwarm.Erdos699
