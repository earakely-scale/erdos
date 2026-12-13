import ErdosSwarm

/-!
Fixture for Erdős #408, `variants.pillai` (Pillai 1929): for `n ≥ 2`,
`⌊(log n - log 2) / log 3⌋₊ + 1 ≤ f n ≤ ⌊log n / log 2⌋₊ + 1`, where `f n` is the least `k ≥ 1`
with `φ^[k] n = 1`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos408

/-- The Results export and the module theorem have the verbatim FC type. -/
example : type_of% @_root_.Erdos408.erdos_408.variants.pillai :=
  ErdosSwarm.Results.erdos_408_variants_pillai

example : type_of% @_root_.Erdos408.erdos_408.variants.pillai :=
  ErdosSwarm.Erdos408.pillai

namespace Erdos408

open Filter
open scoped Topology

-- the FC statement, token for token (FC 408.lean:148-150, inside `namespace Erdos408`)
example (n : ℕ) (hn : 2 ≤ n) :
    ⌊(Real.log n - Real.log 2) / Real.log 3⌋₊ + 1 ≤ f n ∧
      f n ≤ ⌊Real.log n / Real.log 2⌋₊ + 1 :=
  ErdosSwarm.Results.erdos_408_variants_pillai n hn

end Erdos408

open _root_.Erdos408

-- the two integer inequalities behind the bounds
example (n : ℕ) (hn : 1 ≤ n) : 2 ^ f n ≤ 2 * n := two_pow_f_le n hn
example (n : ℕ) (hn : 1 ≤ n) : n ≤ 3 ^ f n := le_three_pow_f n hn
example (n : ℕ) (hn : 1 ≤ n) : f n ≤ Nat.log 2 n + 1 := f_le_log n hn

-- the recursion, and the potential `3 ^ v * o` for `n = 2 ^ v * o`
example (n : ℕ) (hn : 3 ≤ n) : f n = f (Nat.totient n) + 1 := f_eq_succ hn
example (m : ℕ) (hm : Odd m) : m ≤ potential (Nat.totient m) := le_potential_totient_of_odd m hm
example (n : ℕ) (hn : n ≠ 0) : potential n ≤ 3 * potential (Nat.totient n) :=
  potential_le_three_mul hn
example (n : ℕ) (hn : Even n) : 2 * Nat.totient n ≤ n := two_mul_totient_le n hn

/-- info: 'ErdosSwarm.Erdos408.pillai' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos408.pillai

/--
info: 'ErdosSwarm.Results.erdos_408_variants_pillai' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_408_variants_pillai
