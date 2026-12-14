import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos458Small`

FC `458.lean`, line 41 (`erdos_458`), restated token for token with `k ≤ 166` added. The
restated body is checked against `type_of% Erdos458.erdos_458` by `rfl`, and the axioms are
pinned.
-/

namespace Erdos458

example : (type_of% Erdos458.erdos_458) =
    ∀ k : ℕ, lcm_upto ((k + 1).nth Prime - 1)
     < k.nth Prime * lcm_upto (k.nth Prime) := rfl

example :
    ∀ k : ℕ, k ≤ 166 → lcm_upto ((k + 1).nth Prime - 1)
     < k.nth Prime * lcm_upto (k.nth Prime) :=
  ErdosSwarm.Erdos458Small.erdos_458_le_166

example : Nat.count Nat.Prime 998 = 168 := ErdosSwarm.Erdos458Small.count_998

/-- info: 'ErdosSwarm.Erdos458Small.erdos_458_le_166' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos458Small.erdos_458_le_166

end Erdos458
