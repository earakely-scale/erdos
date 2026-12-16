import ErdosSwarm

/-!
# Check: Erdős #888, `erdos_888.variants.primes`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos888/CheckPrimes.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos888.erdos_888.variants.primes :=
  ErdosSwarm.Results.erdos_888_variants_primes

-- The same statement, written out token for token as in FC 888.lean.
section Literal

open Filter

namespace Erdos888

open scoped Classical in
example :
    (fun n : ℕ ↦ (Nat.findGreatest (p n) n : ℝ)) ≫ (fun n : ℕ ↦ (n : ℝ) / Real.log n) :=
  ErdosSwarm.Results.erdos_888_variants_primes

end Erdos888

end Literal

section Steps

open Erdos888

-- The primes in `(0, n]` satisfy the condition, for every `n`.
example (n : ℕ) : RequiredCondition (Nat.primesBelow (n + 1)) n :=
  ErdosSwarm.Erdos888.requiredCondition_primes n

open scoped Classical in
-- So the largest admissible size is at least `π n`.
example (n : ℕ) : Nat.primeCounting n ≤ Nat.findGreatest (p n) n :=
  ErdosSwarm.Erdos888.primeCounting_le n

-- The condition is not vacuous: `{1, 2, 8}` fails it, since `1 ≤ 1 ≤ 2 ≤ 8`,
-- `1 · 1 · 2 · 8 = 16 = 4²` and `1 · 8 ≠ 1 · 2`.
example : ¬ RequiredCondition {1, 2, 8} 8 := by
  intro h
  have := h.2 1 (by decide) 1 (by decide) 2 (by decide) 8 (by decide) (by decide) (by decide)
    (by decide) ⟨4, by decide⟩
  omega

end Steps

/--
info: 'ErdosSwarm.Results.erdos_888_variants_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_888_variants_primes

/--
info: 'ErdosSwarm.Erdos888.requiredCondition_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos888.requiredCondition_primes
