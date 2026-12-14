import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos779Small`

FC `779.lean`, line 41 (`erdos_779`), restated token for token with `(hN : n ≤ 40)` added, the
`n = 40` instance written out, and the axioms pinned.
-/

open Finset Nat

namespace Erdos779

example (n : ℕ) (hn : n ≥ 1) (hN : n ≤ 40) : let P := ∏ i ∈ range (n + 1), nth Nat.Prime i
    ∃ p, p.Prime ∧ (P + p).Prime ∧ nth Nat.Prime n < p ∧ p < P :=
  ErdosSwarm.Erdos779Small.erdos_779_le_40 n hn hN

example : nth Nat.Prime 40 = 179 := ErdosSwarm.Erdos779Small.nth_prime_eq 40 le_rfl

example : ∏ i ∈ range 41, nth Nat.Prime i =
    29819592777931214269172453467810429868925511217482600306406141434158090 :=
  ErdosSwarm.Erdos779Small.prod_nth_prime_eq 40 le_rfl

example : (29819592777931214269172453467810429868925511217482600306406141434158090 + 331).Prime :=
  (ErdosSwarm.Erdos779Small.witnesses_ok 40 (by norm_num) le_rfl).2.1

/-- info: 'ErdosSwarm.Erdos779Small.erdos_779_le_40' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos779Small.erdos_779_le_40

end Erdos779
