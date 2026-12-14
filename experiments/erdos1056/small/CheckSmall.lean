import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos1056Small`

FC `1056.lean`, line 44 (`erdos_1056`), restated token for token with `k ≤ 11 →` added, the
`k = 11` witness written out, and the axioms pinned.
-/

namespace Erdos1056

open Nat

example :
    ∀ k ≥ 2, k ≤ 11 → ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ) (_ : StrictMono boundaries),
    AllModProdEqualsOne p boundaries :=
  ErdosSwarm.Erdos1056Small.erdos_1056_of_le_eleven

example : ∏ n ∈ Finset.Ico 2 3925, n ≡ 1 [MOD 52163] :=
  ErdosSwarm.Erdos1056Small.prod_bd_modEq (j := 0) (by norm_num)

example : ∏ n ∈ Finset.Ico 44872 52162, n ≡ 1 [MOD 52163] :=
  ErdosSwarm.Erdos1056Small.prod_bd_modEq (j := 10) (by norm_num)

/-- info: 'ErdosSwarm.Erdos1056Small.erdos_1056_of_le_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1056Small.erdos_1056_of_le_eleven

end Erdos1056
