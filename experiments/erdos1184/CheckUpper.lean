import ErdosSwarm

/-!
# Check: Erdős #1184, `erdos_1184.variants.upper`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1184/CheckUpper.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1184.erdos_1184.variants.upper :=
  ErdosSwarm.Results.erdos_1184_variants_upper

-- The same statement, written out token for token as in FC 1184.lean.
section Literal

open Filter
open scoped Topology

namespace Erdos1184

example (α : ℝ) (k n : ℕ) (hk : 2 ≤ k)
    (hn : (n : ℝ) ≤ (k : ℝ) ^ α - k) :
    (f n k : ℝ) < k * (α - 1) + k / Real.log k :=
  ErdosSwarm.Results.erdos_1184_variants_upper α k n hk hn

end Erdos1184

end Literal

section Steps

open Erdos1184

-- The distinct large primes `P(n+i) > k` all divide `C(n+k,k)`, for every `n` and `k`.
example (n k : ℕ) : (k + 1) ^ f n k ≤ (n + k).choose k :=
  ErdosSwarm.Erdos1184.succ_pow_f_le_choose n k

-- Small instance: `3 ^ f 5 2 ≤ C(7,2) = 21`, so `f 5 2 ≤ 2`.
example : 3 ^ f 5 2 ≤ 21 := ErdosSwarm.Erdos1184.succ_pow_f_le_choose 5 2

-- The bound below `α = 2`, where `Erdos1184UpperTwo` does not apply: `α = 3/2`.
example (k n : ℕ) (hk : 2 ≤ k) (hn : (n : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) - k) :
    (f n k : ℝ) < k * (3 / 2 - 1) + k / Real.log k :=
  ErdosSwarm.Erdos1184.upper (3 / 2) k n hk hn

end Steps

/--
info: 'ErdosSwarm.Results.erdos_1184_variants_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1184_variants_upper

/--
info: 'ErdosSwarm.Erdos1184.succ_pow_f_le_choose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1184.succ_pow_f_le_choose
