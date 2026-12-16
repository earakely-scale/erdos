import ErdosSwarm

/-!
# Check: Erdős #395, `erdos_395.variants.one`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos395/CheckOne.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos395.erdos_395.variants.one :=
  ErdosSwarm.Results.erdos_395_variants_one

-- The same statement, written out token for token as in FC 395.lean.
section Literal

namespace Erdos395

example : ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) → c / n ≤ (signedSumCount z 1 : ℝ) / 2 ^ n :=
  ErdosSwarm.Results.erdos_395_variants_one

end Erdos395

end Literal

section Steps

open Erdos395

-- The witness `z = (1, i)` consists of unit vectors.
example (i : Fin 2) : ‖ErdosSwarm.Erdos395.zOneI i‖ = 1 :=
  ErdosSwarm.Erdos395.norm_zOneI i

-- No sign pattern brings `±1 ± i` into the closed unit disc.
example : signedSumCount ErdosSwarm.Erdos395.zOneI 1 = 0 :=
  ErdosSwarm.Erdos395.signedSumCount_one_I

end Steps

/--
info: 'ErdosSwarm.Results.erdos_395_variants_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_395_variants_one
