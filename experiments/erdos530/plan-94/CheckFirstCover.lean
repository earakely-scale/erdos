import ErdosSwarm

/-! Root-import checks for brief S3, the first cover of the 47/50 plan. -/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap94
open scoped Classical

-- The exact Plan.lean statement of S3.
example (_hs : SeedFacts) (_hr : GraphRecords) {M : ℕ} (_hm : LargeHost M) :
    Cover M (outerSize M) (6 * w M ^ 18) (firstCost M) :=
  first_cover _hs _hr _hm

-- With the accepted S1 and S2 inputs, the cover holds unconditionally on large hosts.
example {M : ℕ} (hm : LargeHost M) : Cover M (outerSize M) (6 * w M ^ 18) (firstCost M) :=
  first_cover seed_facts (graph_records seed_facts) hm

-- The plan's assembly input: with C1 the first cover gives the outer cover.
example (hsize : OuterLeafSize) : OuterCover :=
  outer_cover_of_parts (first_cover seed_facts (graph_records seed_facts)) hsize

-- The binomial cost of the seed at the cutoff host size `M = 2^448`.
example : (((2 ^ 448 : ℕ).choose (firstSize (2 ^ 448)) : ℕ) : ℝ) ≤
    Real.exp (2 * w (2 ^ 448) ^ 14 * (1 + 9 / 8 * Real.log (m (2 ^ 448)))) := by
  have hm : LargeHost (2 ^ 448) := by
    unfold LargeHost m
    rw [Nat.cast_pow, Nat.cast_ofNat, show (448 : ℕ) = 224 * 2 from rfl, pow_mul,
      Real.sqrt_sq (by positivity)]
  exact seed_choose_le hm

/-- info: 'ErdosSwarm.Erdos530Gap94.first_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_cover

/-- info: 'ErdosSwarm.Erdos530Gap94.first_cover_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_cover_of
