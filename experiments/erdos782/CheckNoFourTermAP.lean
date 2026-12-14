import ErdosSwarm

/-!
# Check: Erdős #782, FC's `variants.no_four_term_ap` (no four squares in arithmetic progression)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos782/CheckNoFourTermAP.lean`
-/

-- FC's statement, written out in full.
example : Set.IsAPOfLengthFree {n : ℕ | IsSquare n} 4 :=
  ErdosSwarm.Results.erdos_782_variants_no_four_term_ap

-- The same through `type_of%`.
example : type_of% @_root_.Erdos782.erdos_782.variants.no_four_term_ap :=
  ErdosSwarm.Results.erdos_782_variants_no_four_term_ap

-- The export is the wrapper applied to the descent.
example : ErdosSwarm.Results.erdos_782_variants_no_four_term_ap =
    ErdosSwarm.Erdos782FourSquaresAP.erdos_782_no_four_term_ap_of_descentStep
      ErdosSwarm.Erdos782.descentStep :=
  rfl

/--
info: 'ErdosSwarm.Results.erdos_782_variants_no_four_term_ap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_782_variants_no_four_term_ap
