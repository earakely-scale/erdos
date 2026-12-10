import ErdosSwarm

/-!
# Checks for the probability briefs T1, T2, T3 and H1 of the 93/100 plan (Erdős #530)

The four statements are restated verbatim from `Plan.lean` and proved in
`Probability.lean`. The examples after them apply T3 to the accepted graph tail, as
`visible_gap_93` does, and evaluate the tilt and the rate: `tilt = 1 + 1/1015`,
`rate = 111/(2·10^9)`, and `host93 N = ⌊N/q⌋` with `q = 186757/216000`.
-/

open ErdosSwarm ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93

example {M : ℕ} (_hm : LargeHost M) :
    sampleCost M + firstFrac * m M * (1 + Real.log (firstLevel / 18)) + finalCost M +
      Real.log ((M : ℝ) + 1) < rate * m M :=
  count_rate _hm

example :
    rate ≤ (kappa - finalFrac) * Real.log tilt - (1 + eta) * Real.log (1 + q * (tilt - 1)) :=
  tilt_rate

example (_h : Erdos530Gap78.IndepTail) (_ht : type_of% @tilt_rate) :
    LeafTail :=
  leaf_tail _h _ht

example (N : ℕ) :
    let M := host93 N
    1 / ((M : ℝ) + 1) ≤ (deletionLaw (host M) delta).real {ω | (survivors M ω).card = N} :=
  exact_size_mass N

example : LeafTail := leaf_tail Erdos530Gap78.indepTail_holds tilt_rate

example : tilt = 1016 / 1015 ∧ rate = 111 / 2000000000 ∧ q = 186757 / 216000 := by
  norm_num [tilt, rate, q, delta]

/-- At `N = 186757` the host has `⌊N/q⌋ = 216000` points. -/
example : host93 186757 = 216000 := by
  rw [host93, show q = 186757 / 216000 by norm_num [q, delta]]
  norm_num

/--
info: 'ErdosSwarm.Erdos530Gap93.count_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms count_rate

/--
info: 'ErdosSwarm.Erdos530Gap93.tilt_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tilt_rate

/--
info: 'ErdosSwarm.Erdos530Gap93.leaf_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms leaf_tail

/--
info: 'ErdosSwarm.Erdos530Gap93.exact_size_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exact_size_mass
