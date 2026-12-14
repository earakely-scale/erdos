import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos414Small`

FC `414.lean`, line 39 (`erdos_414`), restated token for token, then with `m ≤ 10000` and
`n ≤ 10000` added. The restated body is checked against `type_of% Erdos414.erdos_414` by `rfl`,
and the axioms are pinned.
-/

namespace Erdos414

example : (type_of% Erdos414.erdos_414) =
    ∀ᵉ  (m > 0) (n > 0), ∃ i j, h^[i] m = h^[j] n := rfl

example : ∀ᵉ (m > 0) (n > 0), m ≤ 10000 → n ≤ 10000 → ∃ i j, h^[i] m = h^[j] n :=
  ErdosSwarm.Erdos414Small.erdos_414_le_10000

/-- info: 'ErdosSwarm.Erdos414Small.erdos_414_le_10000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos414Small.erdos_414_le_10000

end Erdos414
