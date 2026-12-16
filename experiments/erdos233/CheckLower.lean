import ErdosSwarm

/-!
# Check: Erdős #233, `erdos_233.variants.lower_bound`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos233/CheckLower.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos233.erdos_233.variants.lower_bound :=
  ErdosSwarm.Results.erdos_233_variants_lower_bound

-- The same statement, written out token for token as in FC 233.lean.
section Literal

open Filter Real

namespace Erdos233

example :
    (fun (N : ℕ) => N * (log N)^2) =O[atTop]
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) :=
  ErdosSwarm.Results.erdos_233_variants_lower_bound

end Erdos233

end Literal

section Steps

open Finset

-- Cauchy–Schwarz on the telescoping gaps, for every `N`.
example (N : ℕ) :
    ((Nat.nth Nat.Prime N : ℝ) - 2) ^ 2 ≤ N * ∑ n ∈ range N, ((primeGap n : ℕ) : ℝ) ^ 2 :=
  ErdosSwarm.Erdos233.sq_sub_two_le N

-- Small instance: the first three gaps are `1, 2, 2`, and `(7 − 2)² = 25 ≤ 3 · 9 = 27`.
example : ((Nat.nth Nat.Prime 3 : ℝ) - 2) ^ 2 ≤ 3 * ∑ n ∈ range 3, ((primeGap n : ℕ) : ℝ) ^ 2 :=
  ErdosSwarm.Erdos233.sq_sub_two_le 3

end Steps

/--
info: 'ErdosSwarm.Results.erdos_233_variants_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_233_variants_lower_bound

/-- info: 'ErdosSwarm.Erdos233.sq_sub_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos233.sq_sub_two_le
