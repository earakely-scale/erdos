import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos49Small`

FC `49.lean`, `erdos_49.variants.primes_maximal`, restated token for token and checked against
its `type_of%` by `rfl`. The restated body is then proved with `N ≤ 1000` added and applied
at N = 1000 and at N = 10 (f 10 = 4). The axioms are pinned.
-/

namespace Erdos49

open Filter Asymptotics

example : (type_of% Erdos49.erdos_49.variants.primes_maximal) =
    ∀ N : ℕ, 2 ≤ N → f N = Nat.primeCounting N := rfl

example : ∀ N : ℕ, 2 ≤ N → N ≤ 1000 → f N = Nat.primeCounting N :=
  ErdosSwarm.Erdos49Small.primes_maximal_le

example : f 1000 = Nat.primeCounting 1000 :=
  ErdosSwarm.Erdos49Small.primes_maximal_le 1000 (by norm_num) le_rfl

example : f 10 = 4 :=
  (ErdosSwarm.Erdos49Small.primes_maximal_le 10 (by norm_num) (by norm_num)).trans (by decide)

/-- info: 'ErdosSwarm.Erdos49Small.primes_maximal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos49Small.primes_maximal_le

end Erdos49
