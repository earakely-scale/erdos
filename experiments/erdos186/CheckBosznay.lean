import ErdosSwarm

/-!
# Check: Erdős #186, `erdos_186.variants.bosznay`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos186/CheckBosznay.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos186.erdos_186.variants.bosznay :=
  ErdosSwarm.Results.erdos_186_variants_bosznay

-- The same statement, written out token for token as in FC 186.lean.
section Literal

open Filter Topology

namespace Erdos186

example :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ F N :=
  ErdosSwarm.Results.erdos_186_variants_bosznay

end Erdos186

end Literal

section Steps

-- The constant is `1/3`, from `N = 3` on.
example (N : ℕ) (hN : 3 ≤ N) :
    (1 / 3 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ Erdos186.F N :=
  ErdosSwarm.Erdos186.quarter_le_F hN

-- `F(N) ≥ m` whenever `3m⁴ ≤ N`.
example (m N : ℕ) (hN : 3 * m ^ 4 ≤ N) : m ≤ Erdos186.F N :=
  ErdosSwarm.Erdos186.le_F hN

-- Bosznay's set `{i² + (m³ + 1)·i : 1 ≤ i ≤ m}` has `m` elements and is non-averaging.
example (m : ℕ) : (ErdosSwarm.Erdos186.bosznaySet m).card = m :=
  ErdosSwarm.Erdos186.bosznaySet_card m

example (m : ℕ) : Erdos186.NonAveraging (ErdosSwarm.Erdos186.bosznaySet m) :=
  ErdosSwarm.Erdos186.bosznaySet_nonAveraging m

-- Small cases agree with FC's decidable definition: for `m = 3` the set is `{29, 60, 93}`.
example : ErdosSwarm.Erdos186.bosznaySet 3 = {29, 60, 93} := by decide

example : Erdos186.NonAveraging {29, 60, 93} := by decide

end Steps

/--
info: 'ErdosSwarm.Results.erdos_186_variants_bosznay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_186_variants_bosznay
