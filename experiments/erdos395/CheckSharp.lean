import ErdosSwarm

/-!
# Check: Erdős #395, `erdos_395.variants.sharp`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos395/CheckSharp.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos395.erdos_395.variants.sharp :=
  ErdosSwarm.Results.erdos_395_variants_sharp

-- The same statement, written out token for token as in FC 395.lean.
section Literal

namespace Erdos395

example : ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ z : Fin n → ℂ,
    (∀ i, ‖z i‖ = 1) ∧ (signedSumCount z √2 : ℝ) / 2 ^ n ≤ C / n :=
  ErdosSwarm.Results.erdos_395_variants_sharp

end Erdos395

end Literal

section Steps

open Erdos395

-- The central binomial bound `C(m, ⌊m/2⌋)² (m+1) ≤ 4ᵐ`.
example (m : ℕ) : (m.choose (m / 2)) ^ 2 * (m + 1) ≤ 4 ^ m :=
  ErdosSwarm.Erdos395.choose_half_sq_mul_le m

-- The count for the witness `zSharp n` (`1` on the first `⌊n/2⌋` coordinates, `i` after).
example (n : ℕ) :
    signedSumCount (ErdosSwarm.Erdos395.zSharp n) √2 ≤
      (2 * (n / 2).choose (n / 2 / 2)) * (2 * (n - n / 2).choose ((n - n / 2) / 2)) :=
  ErdosSwarm.Erdos395.signedSumCount_zSharp_le n

end Steps

/--
info: 'ErdosSwarm.Results.erdos_395_variants_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_395_variants_sharp
