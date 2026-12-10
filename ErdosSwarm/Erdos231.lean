import FormalConjectures.ErdosProblems.«231»

/-!
# Erdős problem 231

The binary word `010` has length `2^2 - 1`. Its only adjacent blocks of equal
positive length are pairs of single letters, and the two letters always differ.
-/

namespace ErdosSwarm.Erdos231

/-- The binary word `010` refutes the proposed bound for abelian squares. -/
theorem not_forall_containsAbelianSquare : type_of% @_root_.Erdos231.erdos_231 := by
  intro hall
  have hfree : ¬ _root_.Erdos231.ContainsAbelianSquare ([0, 1, 0] : List (Fin 2)) := by decide
  exact hfree (hall 2 le_rfl _ rfl)

end ErdosSwarm.Erdos231
