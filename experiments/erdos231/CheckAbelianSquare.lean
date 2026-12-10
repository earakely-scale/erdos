import ErdosSwarm

/-! # Checks for the abelian-square counterexample to Erdős problem 231 -/

example : type_of% @_root_.Erdos231.erdos_231 := ErdosSwarm.Results.erdos_231

namespace Erdos231

example :
    ¬ ∀ k : ℕ, 2 ≤ k → ∀ S : List (Fin k), S.length = 2 ^ k - 1 → ContainsAbelianSquare S :=
  ErdosSwarm.Results.erdos_231

example : ¬ ContainsAbelianSquare ([0, 1, 0] : List (Fin 2)) := by decide

example : ¬ ContainsAbelianSquare ([0, 1, 0, 2, 0, 1, 0] : List (Fin 3)) := by decide

example : ContainsAbelianSquare ([0, 1, 1] : List (Fin 2)) := by decide

end Erdos231

/-- info: 'ErdosSwarm.Results.erdos_231' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_231
