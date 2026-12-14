import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos694Small`

FC `694.lean`, `erdos_694.variants.carmichael`, restated token for token and checked against its
`type_of%` by `rfl`. The theorem then rules out every witness `0 < n ≤ 100`, a few certificate
entries are evaluated, and the axioms are pinned.
-/

namespace Erdos694

open Filter Topology Real

example : (type_of% Erdos694.erdos_694.variants.carmichael) =
    ∃ n > 0, ∃! m, Nat.totient m = n := rfl

example : ¬ ∃ n > 0, n ≤ 100 ∧ ∃! m, Nat.totient m = n :=
  ErdosSwarm.Erdos694Small.carmichael_le_100

-- The preimage bound: every `m` with `0 < φ m ≤ 100` is at most `839`.
example : ErdosSwarm.Erdos694Small.bound 100 = 839 := ErdosSwarm.Erdos694Small.bound_100

-- Two certificate entries: `φ 1 = φ 2 = 1` and `φ 420 = φ 97 = 96`.
example : ErdosSwarm.Erdos694Small.cert.getD 1 0 = 2 := by decide
example : Nat.totient 420 = 96 ∧ Nat.totient (ErdosSwarm.Erdos694Small.cert.getD 420 0) = 96 := by
  rw [← ErdosSwarm.Erdos694Small.phiC_eq, ← ErdosSwarm.Erdos694Small.phiC_eq]
  decide +kernel

/-- info: 'ErdosSwarm.Erdos694Small.carmichael_le_100' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos694Small.carmichael_le_100

end Erdos694
