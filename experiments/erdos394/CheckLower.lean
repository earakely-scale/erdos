import ErdosSwarm

/-!
# Check: Erdős #394, `erdos_394.variants.lower_bound`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos394/CheckLower.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos394.erdos_394.variants.lower_bound :=
  ErdosSwarm.Results.erdos_394_variants_lower_bound

-- The same statement, written out token for token as in FC 394.lean.
section Literal

open Nat Filter Finset
open scoped Asymptotics Topology Nat

namespace Erdos394

example :
    (fun x ↦ x ^ 2 / Real.log x) ≪
    (fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, (t 2 n : ℝ)) :=
  ErdosSwarm.Results.erdos_394_variants_lower_bound

end Erdos394

end Literal

section Steps

open Erdos394

-- `t₂(p) ≥ p − 1` for every prime `p`.
example {p : ℕ} (hp : p.Prime) : p - 1 ≤ t 2 p :=
  ErdosSwarm.Erdos394.pred_le_t_two hp

-- The primes in `(y, n]` bound the sum below, for every `y ≤ n` with `n ≥ 2`.
example (n y : ℕ) (hyn : y ≤ n) (hn : 2 ≤ n) :
    (y : ℝ) / Real.log n * (Chebyshev.theta n - Chebyshev.theta y) ≤
      ∑ k ∈ Finset.Icc 1 n, (t 2 k : ℝ) :=
  ErdosSwarm.Erdos394.mul_theta_sub_le_sum n y hyn hn

-- The bound `t₂(p) ≥ p − 1` is sharp: `t₂(7) = 6`, since `7 ∣ 6 · 7` and `7 ∤ m(m+1)` for
-- `0 < m < 6`.
example : t 2 7 = 6 :=
  t_eq_of (by norm_num) (by decide) (by decide)

end Steps

/--
info: 'ErdosSwarm.Results.erdos_394_variants_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_394_variants_lower_bound

/--
info: 'ErdosSwarm.Erdos394.pred_le_t_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos394.pred_le_t_two
