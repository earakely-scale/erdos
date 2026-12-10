import ErdosSwarm

/-!
# Check: Erdős #338, Bateman's basis `{1} ∪ hℕ⁺`

FC `erdos_338.variants.bateman` (338.lean:165): for `h ≥ 3` the set `{1} ∪ {x > 0 : h ∣ x}` has
basis order `h` and no restricted order. It is proved in full and exported from `Results.lean`.

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos338/CheckBateman.lean`
-/

open Erdos338

-- The FC statement, restated verbatim.
example (h : ℕ) (hh : 3 ≤ h) :
    basisOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) = h ∧
      ¬ ∃ t, HasRestrictedOrder (insert 1 {x : ℕ | 0 < x ∧ h ∣ x}) t :=
  ErdosSwarm.Results.erdos_338_variants_bateman h hh

-- The pieces.
example (h : ℕ) (hh : 0 < h) : HasOrder (ErdosSwarm.Erdos338.batemanSet h) h :=
  ErdosSwarm.Erdos338.hasOrder_bateman hh
example (h : ℕ) (hh : 3 ≤ h) : ¬ HasOrder (ErdosSwarm.Erdos338.batemanSet h) (h - 1) :=
  ErdosSwarm.Erdos338.not_hasOrder_bateman_pred hh
example (h : ℕ) (hh : 3 ≤ h) :
    ¬ ∃ t, HasRestrictedOrder (ErdosSwarm.Erdos338.batemanSet h) t :=
  ErdosSwarm.Erdos338.not_hasRestrictedOrder_bateman hh

-- A concrete instance: `h = 3` gives basis order `3`.
example : basisOrder (insert 1 {x : ℕ | 0 < x ∧ 3 ∣ x}) = 3 :=
  (ErdosSwarm.Erdos338.bateman 3 le_rfl).1

/--
info: 'ErdosSwarm.Results.erdos_338_variants_bateman' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_338_variants_bateman

/--
info: 'ErdosSwarm.Erdos338.not_hasRestrictedOrder_bateman' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos338.not_hasRestrictedOrder_bateman
