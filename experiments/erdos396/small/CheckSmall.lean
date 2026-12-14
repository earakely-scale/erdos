import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos396Small`

FC `396.lean`, line 37 (`erdos_396`), restated token for token with `k ≤ 11` added. The
restated body is checked against `type_of% Erdos396.erdos_396` by `rfl`, and the axioms are
pinned.
-/

namespace Erdos396

open Nat

example : (type_of% Erdos396.erdos_396) =
    ∀ k : ℕ, ∃ n : ℕ, descFactorial n (k + 1) ∣ centralBinom n := rfl

example : ∀ k : ℕ, k ≤ 11 → ∃ n : ℕ, descFactorial n (k + 1) ∣ centralBinom n :=
  ErdosSwarm.Erdos396Small.erdos_396_le_11

/-- info: 'ErdosSwarm.Erdos396Small.erdos_396_le_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos396Small.erdos_396_le_11

end Erdos396
